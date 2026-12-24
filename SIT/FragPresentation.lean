import SIT.FragPresentationDef
import SIT.FragCompile
import SIT.FragAdmissionSound
import SIT.FragModalPipeline

/-!
# Equivalence of the relational and functional presentations

For a fixed arithmetic definition of length at 2,3 we have two model
transfers. Expansion recovers the full induction scheme, including
arbitrary nested sharp binders with parameters. The converse requires
the length definition to have its intended meaning in the given model.
-/
namespace SIT.FragPresentation
open FragBuss Semantics
variable {D : Type} {R : Ops D} {L : Fm} {i : Nat}

def Agree (n : Nat) (σ τ : Val D) := ∀ j, j < n → σ j = τ j

theorem Agree.weaken {n m : Nat} {σ τ : Val D} (e : Agree n σ τ) (h : m ≤ n) :
    Agree m σ τ := fun j hj => e j (Nat.lt_of_lt_of_le hj h)

theorem Agree.update {n : Nat} {σ τ : Val D} (e : Agree n σ τ) (j : Nat) (d : D) :
    Agree n (set σ j d) (set τ j d) := by
  intro a ha
  simp only [Semantics.set,e a ha]

theorem uniform_eval_support (t : Term) :
    ∃ n, ∀ {X : Type} (R : Ops X) σ τ, Agree n σ τ → R.eval σ t = R.eval τ t := by
  induction t with
  | zero | one => exact ⟨0,fun {_} _ _ _ _ => rfl⟩
  | var j => exact ⟨j+1,fun {_} _ _ _ e => e _ (Nat.lt_succ_self _)⟩
  | succ t ih | len t ih | half t ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun {_} R σ τ e => by simp only [Ops.eval,h R σ τ e]⟩
  | add t u ih jh | mul t u ih jh | msp t u ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := jh
    exact ⟨max n m,fun {_} R σ τ e => by simp only [Ops.eval,
      h R σ τ (e.weaken (Nat.le_max_left _ _)),g R σ τ (e.weaken (Nat.le_max_right _ _))]⟩

theorem uniform_support (a : Formula) :
    ∃ n, ∀ {X : Type} (R : Ops X) σ τ, Agree n σ τ → (R.sat σ a ↔ R.sat τ a) := by
  induction a with
  | eq t u | le t u =>
    obtain ⟨n,h⟩ := uniform_eval_support t
    obtain ⟨m,g⟩ := uniform_eval_support u
    exact ⟨max n m,fun {_} R σ τ e => by simp only [Ops.sat,
      h R σ τ (e.weaken (Nat.le_max_left _ _)),g R σ τ (e.weaken (Nat.le_max_right _ _))]⟩
  | imp a b ih jh | iff a b ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := jh
    exact ⟨max n m,fun {_} R σ τ e => by simp only [Ops.sat,
      h R σ τ (e.weaken (Nat.le_max_left _ _)),g R σ τ (e.weaken (Nat.le_max_right _ _))]⟩
  | neg a ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun {_} R σ τ e => not_congr (h R σ τ e)⟩
  | all x a ih | ex x a ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun {_} R _ _ e => by simp only [Ops.sat,fun v => h R _ _ (e.update x v)]⟩
  | ball x t a ih | bex x t a ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := uniform_eval_support t
    refine ⟨max n m,fun {_} R σ τ e => ?_⟩
    simp only [Ops.sat,fun v => h R _ _ ((e.weaken (Nat.le_max_left _ _)).update x v),
      fun v => g R _ _ ((e.weaken (Nat.le_max_right _ _)).update x v)]

theorem eval_support (R : Ops D) (t : Term) :
    ∃ n, ∀ σ τ, Agree n σ τ → R.eval σ t = R.eval τ t := by
  obtain ⟨n,h⟩ := uniform_eval_support t
  exact ⟨n,h R⟩

theorem support (R : Ops D) (a : Formula) :
    ∃ n, ∀ σ τ, Agree n σ τ → (R.sat σ a ↔ R.sat τ a) := by
  obtain ⟨n,h⟩ := uniform_support a
  exact ⟨n,h R⟩

/-- Reindex the actual induction variable as 0 and the finite list of
parameters into the range starting at 5. This reserves 1 even at bound
occurrences and protects the argument slots of the length graph. -/
theorem induction_matrix_for {old : Bool} (cl : Clean L) (hb : Supports old R) (hl : Means R L)
    (a : Formula) (ha : a.test i = true) (p : old = true → a.plain = true)
    (x : Nat) (σ : Val D) :
    ∃ (b : Fm) (τ : Val D), admits L i b = true ∧ b.WF ∧ 1 ∉ b.vars ∧
      (old = true → oldGuards b = true) ∧
      ∀ d, R.graphs.sat (set τ 0 d) b ↔ R.sat (set σ x d) a := by
  obtain ⟨n,hs⟩ := support R a
  let ρ : Nat → Nat := fun y => if y = x then 0 else if y < n then y+5 else 5
  have low : Below (n+6) ρ := by
    refine ⟨by omega,?_⟩
    intro y
    unfold ρ active
    by_cases e : y = x <;> by_cases f : y < n <;> simp [e,f] <;> omega
  obtain ⟨ba,ra⟩ := Formula.test_iff.mp ha
  obtain ⟨b,hb',wf,na,g,h⟩ := compileFor cl hb hl a ba p low
  let τ : Val D := fun j => σ (j-5)
  refine ⟨b,τ,admits_iff.mpr ⟨_,hb',ra⟩,wf,na,g,?_⟩
  intro d
  refine (h _).trans (hs _ _ ?_)
  intro y hy
  by_cases e : y = x <;> simp [ρ,τ,Semantics.set,e,hy]

theorem induction_matrix (cl : Clean L) (hb : R.Basic) (hl : Means R L)
    (a : Formula) (ha : a.test i = true) (x : Nat) (σ : Val D) :
    ∃ (b : Fm) (τ : Val D), admits L i b = true ∧ b.WF ∧ 1 ∉ b.vars ∧
      ∀ d, R.graphs.sat (set τ 0 d) b ↔ R.sat (set σ x d) a := by
  obtain ⟨b,τ,u,v,w,_,g⟩ := induction_matrix_for cl (.extended hb) hl a ha (by simp) x σ
  exact ⟨b,τ,u,v,w,g⟩

def oldAdmits (L : Fm) (i : Nat) (a : Fm) := admits L i a && oldGuards a

theorem recover_for {old : Bool} (cl : Clean L) (hb : Supports old R) (hl : Means R L)
    (ind : FragCalc.Induction (if old then oldAdmits L i else admits L i) R.graphs)
    (a : Formula) (ha : a.test i = true) (p : old = true → a.plain = true)
    (x : Nat) (σ : Val D) (start : R.sat (set σ x R.zero) a)
    (step : ∀ z, R.sat (set σ x z) a → R.sat (set σ x (R.succ z)) a) (d : D) :
    R.sat (set σ x d) a := by
  obtain ⟨b,τ,ab,wf,na,g,h⟩ := induction_matrix_for cl hb hl a ha p x σ
  have I := ind b (by cases old <;> simp_all [oldAdmits]) wf na τ
  have erase (u v : D) :
      R.graphs.sat (set (set τ 1 u) 0 v) b ↔ R.graphs.sat (set τ 0 v) b := by
    apply R.graphs.sat_free
    intro k hk
    have hne : k ≠ 1 := by
      intro he
      subst k
      exact hk (Form.fresh_of_not_mem_vars na)
    simp only [Semantics.set,if_neg hne]
  simp only [Form.inductionAx, Form.eq, Str.sat, Str.sat_conj, Str.atomic,
    set_self, set_other (by decide : 1 ≠ 0), erase,h] at I
  refine I ⟨?_,?_⟩ d
  · rintro v (e : v = R.zero)
    exact e.symm ▸ start
  · intro v hv w e
    change R.succ v = w at e
    exact e ▸ step v (hv _ rfl)

theorem recover (cl : Clean L) (hb : R.Basic) (hl : Means R L)
    (ind : FragCalc.Induction (admits L i) R.graphs) : R.Models i :=
  ⟨hb,fun a ha => recover_for (i := i) cl (.extended hb) hl ind a ha (by simp)⟩

theorem recover_plain (cl : Clean L) (hb : R.PlainRecursion) (hl : Means R L)
    (ind : FragCalc.Induction (oldAdmits L i) R.graphs) : R.PlainInduction i :=
  fun a p ha => recover_for (old := true) (i := i) cl
    ⟨hb.discrete,hb.half_iff,by simp⟩ hl ind a ha (fun _ => p)

theorem models_iff (cl : Clean L) (hb : R.Basic) (hl : Means R L) :
    R.Models i ↔ FragCalc.Induction (admits L i) R.graphs :=
  ⟨fun h => sound h hl,recover cl hb hl⟩

theorem expand_full (cl : Clean L) (m : FragModal.Model (theory L cl.wf i)) :
    ∃ R : Ops m.D, R.Models i ∧ R.graphs = m.M ∧ Means R L := by
  obtain ⟨R,e,h,g⟩ := expand m.hb cl.free
  have hI : FragCalc.Induction (admits L i) R.graphs := by rw [← e]; exact m.hi
  exact ⟨R,recover cl h g hI,e.symm,g⟩

theorem expansion (hL : Clean L) (hi : 1 ≤ i) :
    FragModal.Expansion (theory L hL.wf i) := by
  intro m
  obtain ⟨R,h,e,_⟩ := expand_full hL m
  exact ⟨R,h.weaken hi,e⟩

/-- Equivalence for arbitrary relational conclusions, once the supplied
length graph is correct in the functional models of the desired level. -/
theorem provable_iff (cl : Clean L)
    (hl : ∀ {X : Type} (S : Ops X), S.Models i → Means S L) {a : Fm} (hw : a.WF) :
    (theory L cl.wf i).Proves a ↔ ∀ {X : Type} (S : Ops X), S.Models i → S.graphs.Valid a := by
  constructor
  · intro d X S h
    exact FragCalc.sound (models_extension S h.toBasic (hl S h)) (sound h (hl S h)) d
  · intro H
    apply (FragModal.proves_iff _ hw).mpr
    intro m
    obtain ⟨S,h,e,_⟩ := expand_full cl m
    rw [← e]
    exact H S h
end SIT.FragPresentation
