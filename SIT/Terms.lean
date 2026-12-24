import SIT.Numeral
import SIT.Standard

/-!
# Translating functional terms to relational formulas

Each binary node binds two new variables for the values of its
children. The auxiliary names are chosen outside the input variables
and the output. The same binding construction handles comparisons.
-/

namespace SIT.DSL

open Form Semantics

/-- An index strictly greater than every index in the given list. -/
def spare (xs : List Nat) : Nat := xs.sum + 1

theorem lt_spare {x : Nat} {xs : List Nat} (h : x ∈ xs) : x < spare xs := by
  unfold spare
  apply Nat.lt_succ_of_le
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [List.sum_cons]
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ h => exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem spare_not_mem (xs : List Nat) : spare xs ∉ xs :=
  fun h => Nat.lt_irrefl _ (lt_spare h)

inductive Tm where
  | var (i : Nat)
  | lit (n : Nat)
  | add (a b : Tm)
  | mul (a b : Tm)
  deriving DecidableEq, Repr

namespace Tm

def eval (τ : Nat → Nat) : Tm → Nat
  | .var i => τ i
  | .lit n => n
  | .add a b => a.eval τ + b.eval τ
  | .mul a b => a.eval τ * b.eval τ

def vars : Tm → List Nat
  | .var i => [i]
  | .lit _ => []
  | .add a b | .mul a b => a.vars ++ b.vars

private def two (xs : List Nat) (A B : Nat → Fm) (R : Nat → Nat → Fm) : Fm :=
  let u := spare xs
  let v := spare (u :: xs)
  ex u (conj (A u) (ex v (conj (B v) (R u v))))

def graph : Tm → Nat → Fm
  | .var i, x => Form.eq x i
  | .lit n, x => Numeral.num x n
  | .add a b, x => two (a.vars ++ b.vars ++ [x]) (graph a) (graph b)
      (fun u v => atom (.add u v x))
  | .mul a b, x => two (a.vars ++ b.vars ++ [x]) (graph a) (graph b)
      (fun u v => atom (.mul u v x))

def eqF (a b : Tm) : Fm :=
  two (a.vars ++ b.vars ++ []) a.graph b.graph Form.eq

def leF (a b : Tm) : Fm :=
  two (a.vars ++ b.vars ++ []) a.graph b.graph (fun u v => atom (.le u v))

private theorem two_wf (xs : List Nat) {A B : Nat → Fm} {R : Nat → Nat → Fm}
    (ha : ∀ u, (A u).WF) (hb : ∀ v, (B v).WF) (hr : ∀ u v, (R u v).WF) :
    (two xs A B R).WF :=
  ⟨ha _, hb _, hr _ _⟩

theorem wf (t : Tm) (x : Nat) : (t.graph x).WF := by
  induction t generalizing x with
  | var _ => exact True.intro
  | lit n => exact Numeral.wf x n
  | add _ _ ha hb | mul _ _ ha hb =>
    rw [graph]
    exact two_wf _ ha hb (fun _ _ => True.intro)

theorem eqF_wf (a b : Tm) : (a.eqF b).WF :=
  two_wf _ a.wf b.wf (fun _ _ => True.intro)

theorem leF_wf (a b : Tm) : (a.leF b).WF :=
  two_wf _ a.wf b.wf (fun _ _ => True.intro)

private theorem two_fresh (xs : List Nat) {A B : Nat → Fm} {R : Nat → Nat → Fm}
    {i : Nat}
    (ha : ∀ u, i ≠ u → (A u).Fresh i)
    (hb : ∀ v, i ≠ v → (B v).Fresh i)
    (hr : ∀ u v, i ≠ u → i ≠ v → (R u v).Fresh i) :
    (two xs A B R).Fresh i := by
  let u := spare xs
  let v := spare (u :: xs)
  by_cases hu : i = u
  · exact Or.inl hu
  apply Or.inr
  refine ⟨ha u hu, ?_⟩
  by_cases hv : i = v
  · exact Or.inl hv
  · exact Or.inr ⟨hb v hv, hr u v hu hv⟩

theorem fresh (t : Tm) {x i : Nat} (hi : i ≠ x) (h : i ∉ t.vars) :
    (t.graph x).Fresh i := by
  induction t generalizing x with
  | var j =>
    simpa [graph, Form.eq, Fresh, Atom.vars, hi] using (show i ≠ j by simpa [vars] using h)
  | lit n => exact Numeral.fresh n hi
  | add a b ha hb | mul a b ha hb =>
    rw [graph]
    simp only [vars, List.mem_append, not_or] at h
    exact two_fresh _ (fun _ hu => ha hu h.1) (fun _ hv => hb hv h.2)
      (fun _ _ hu hv => by simp [Fresh, Atom.vars, hi, hu, hv])

theorem eqF_fresh (a b : Tm) {i : Nat} (h : i ∉ a.vars ++ b.vars) :
    (a.eqF b).Fresh i := by
  simp only [List.mem_append, not_or] at h
  unfold eqF
  exact two_fresh _ (fun _ hu => a.fresh hu h.1) (fun _ hv => b.fresh hv h.2)
    (fun _ _ hu hv => by simp [Form.eq, Fresh, Atom.vars, hu, hv])

theorem leF_fresh (a b : Tm) {i : Nat} (h : i ∉ a.vars ++ b.vars) :
    (a.leF b).Fresh i := by
  simp only [List.mem_append, not_or] at h
  unfold leF
  exact two_fresh _ (fun _ hu => a.fresh hu h.1) (fun _ hv => b.fresh hv h.2)
    (fun _ _ hu hv => by simp [Fresh, Atom.vars, hu, hv])

variable {D : Type} {M : Str D}

/-- Evaluate the two auxiliary variables once. The variable updates
    preserve the given assignment on both terms. -/
private theorem two_correct (a b : Tm) (s : Standard M) (σ : Val D) (τ : Nat → Nat)
    (extra : List Nat) (R : Nat → Nat → Fm) (Q : Prop)
    (ha : ∀ x (ρ : Val D), x ∉ a.vars → (∀ i ∈ a.vars, ρ i = s.emb (τ i)) →
      (M.sat ρ (a.graph x) ↔ ρ x = s.emb (a.eval τ)))
    (hb : ∀ x (ρ : Val D), x ∉ b.vars → (∀ i ∈ b.vars, ρ i = s.emb (τ i)) →
      (M.sat ρ (b.graph x) ↔ ρ x = s.emb (b.eval τ)))
    (h : ∀ i ∈ a.vars ++ b.vars, σ i = s.emb (τ i))
    (hr : ∀ u v, v ≠ u → u ∉ extra → v ∉ extra →
      (M.sat (set (set σ u (s.emb (a.eval τ))) v (s.emb (b.eval τ))) (R u v) ↔ Q)) :
    M.sat σ (two (a.vars ++ b.vars ++ extra) a.graph b.graph R) ↔ Q := by
  let xs := a.vars ++ b.vars ++ extra
  let u := spare xs
  let v := spare (u :: xs)
  have hu : u ∉ xs := spare_not_mem _
  have hv : v ∉ u :: xs := spare_not_mem _
  simp only [xs, List.mem_append, List.mem_cons, not_or] at hu hv
  have h₁ (d : D) : M.sat (set σ u d) (a.graph u) ↔ d = s.emb (a.eval τ) := by
    rw [ha u _ hu.1.1, set_self]
    intro i hi
    have hne : i ≠ u := fun e => hu.1.1 (e ▸ hi)
    exact (set_other hne σ d).trans (h i (List.mem_append_left _ hi))
  have h₂ (d e : D) : M.sat (set (set σ u d) v e) (b.graph v) ↔ e = s.emb (b.eval τ) := by
    rw [hb v _ hv.2.1.2, set_self]
    intro i hi
    have hne : i ≠ u := fun t => hu.1.2 (t ▸ hi)
    have hne' : i ≠ v := fun t => hv.2.1.2 (t ▸ hi)
    rw [set_other hne', set_other hne]
    exact h i (List.mem_append_right _ hi)
  change M.sat σ (ex u (conj (a.graph u) (ex v (conj (b.graph v) (R u v))))) ↔ Q
  simp only [Str.sat_ex, Str.sat_conj, h₁, h₂, exists_eq_left]
  exact hr u v hv.1 hu.2 hv.2.2

theorem correct (t : Tm) (s : Standard M) (x : Nat) (σ : Val D) (τ : Nat → Nat)
    (hx : x ∉ t.vars) (h : ∀ i ∈ t.vars, σ i = s.emb (τ i)) :
    M.sat σ (t.graph x) ↔ σ x = s.emb (t.eval τ) := by
  induction t generalizing x σ with
  | var i =>
    change σ x = σ i ↔ σ x = s.emb (τ i)
    rw [h i (by simp [vars])]
  | lit n => exact s.num_iff σ x n
  | add a b ha hb | mul a b ha hb =>
    rw [graph]
    apply two_correct a b s σ τ [x] _ _ ha hb h
    intro u v hvu hu hv
    have hux : x ≠ u := Ne.symm (by simpa using hu)
    have hvx : x ≠ v := Ne.symm (by simpa using hv)
    simp only [Str.sat, Str.atomic, set_other (Ne.symm hvu), set_self,
      set_other hvx, set_other hux, eval]
    first | exact s.add _ _ _ | exact s.mul _ _ _

theorem eqF_correct (a b : Tm) (s : Standard M) (σ : Val D) (τ : Nat → Nat)
    (h : ∀ i ∈ a.vars ++ b.vars, σ i = s.emb (τ i)) :
    M.sat σ (a.eqF b) ↔ a.eval τ = b.eval τ := by
  unfold eqF
  apply two_correct a b s σ τ [] _ _ (fun x ρ => a.correct s x ρ τ)
    (fun x ρ => b.correct s x ρ τ) h
  intro u v hvu _ _
  simp only [Form.eq, Str.sat, Str.atomic, set_other (Ne.symm hvu), set_self]
  exact ⟨s.inj, congrArg s.emb⟩

theorem leF_correct (a b : Tm) (s : Standard M) (σ : Val D) (τ : Nat → Nat)
    (h : ∀ i ∈ a.vars ++ b.vars, σ i = s.emb (τ i)) :
    M.sat σ (a.leF b) ↔ a.eval τ ≤ b.eval τ := by
  unfold leF
  apply two_correct a b s σ τ [] _ _ (fun x ρ => a.correct s x ρ τ)
    (fun x ρ => b.correct s x ρ τ) h
  intro u v hvu _ _
  simp only [Str.sat, Str.atomic, set_other (Ne.symm hvu), set_self, s.le]

end Tm
end SIT.DSL
