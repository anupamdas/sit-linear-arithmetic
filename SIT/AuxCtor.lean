import SIT.ScanCuts
import SIT.WordParam

/-!
# Arithmetic graphs of the ordinary word constructors

Input arguments are codes at 2, 3 and 4, the result at 0.
Each graph tests decoded words and the literal tagged concatenation,
uniformly in every arithmetic model.
-/
namespace SIT.Aux
open Semantics Form Param Scan Words

def args (xs : List Nat) : Ctx where
  X m := Val m.D
  names := xs
  sat _ σ x := ∀ i ∈ xs, σ i = x i
  localize h e := fun i hi => (e i hi).trans (h i hi)

theorem arg {xs : List Nat} {i : Nat} (hi : i ∈ xs) :
    Num (args xs) (fun _ x => x i) := by
  intro y _
  refine ⟨Form.eq y i,trivial,?_,?_⟩
  · intro k hk
    have hy : k ≠ y := fun e => hk (List.mem_cons.mpr (.inl e))
    have hi' : k ≠ i := fun e => hk (List.mem_cons.mpr (.inr (e.symm ▸ hi)))
    simp [Form.eq,Fresh,Atom.vars,hy,hi']
  · intro m σ x h
    change σ y = σ i ↔ _
    rw [h i hi]

theorem tag (Γ : Ctx) (d : Tok) : WNum Γ (fun m _ => m.R.word [d]) :=
  ⟨Num.const Γ 16,Num.const Γ (digit d)⟩

def Graph1 (t : Tok) (m : Model) (σ : Val m.D) :=
  ∃ a : m.R.Word, a.code = σ 2 ∧ (m.R.word [t] ⋄ a).code = σ 0

def Graph2 (t : Tok) (m : Model) (σ : Val m.D) :=
  ∃ a b : m.R.Word, a.code = σ 2 ∧ b.code = σ 3 ∧ (m.R.word [t] ⋄ a ⋄ b).code = σ 0

def Graph3 (t : Tok) (m : Model) (σ : Val m.D) :=
  ∃ a b c : m.R.Word, a.code = σ 2 ∧ b.code = σ 3 ∧ c.code = σ 4 ∧
    (m.R.word [t] ⋄ a ⋄ b ⋄ c).code = σ 0

theorem graph1 (t : Tok) : Pred (args [0,2]) (Graph1 t) := by
  unfold Graph1
  apply Pred.exWord
  intro Δ ρ e a ha
  exact (ha.code.eq ((arg (i := 2) (xs := [0,2]) (by decide)).lift e)).and
    (((tag Δ t).cat ha).code.eq ((arg (i := 0) (xs := [0,2]) (by decide)).lift e))

theorem graph2 (t : Tok) : Pred (args [0,2,3]) (Graph2 t) := by
  unfold Graph2
  apply Pred.exWord
  intro Δ ρ e a ha
  apply Pred.exWord
  intro Θ s f b hb
  have g := e.comp f
  have hi := fun i (h : i ∈ [0,2,3]) => (arg h).lift g
  exact ((ha.lift f).code.eq (hi 2 (by decide))).and
    ((hb.code.eq (hi 3 (by decide))).and
      (((tag Θ t).cat ((ha.lift f).cat hb)).code.eq (hi 0 (by decide))))

theorem graph3 (t : Tok) : Pred (args [0,2,3,4]) (Graph3 t) := by
  unfold Graph3
  apply Pred.exWord
  intro Δ ρ e a ha
  apply Pred.exWord
  intro Θ s f b hb
  apply Pred.exWord
  intro Λ u h c hc
  have g := e.comp (f.comp h)
  have hi := fun i (h : i ∈ [0,2,3,4]) => (arg h).lift g
  have A := ha.lift (f.comp h)
  have B := hb.lift h
  exact (A.code.eq (hi 2 (by decide))).and ((B.code.eq (hi 3 (by decide))).and
    ((hc.code.eq (hi 4 (by decide))).and
      (((tag Λ t).cat (A.cat (B.cat hc))).code.eq (hi 0 (by decide)))))

noncomputable def ctor1 (t : Tok) : Fm := Classical.choose (graph1 t)
noncomputable def ctor (t : Tok) : Fm := Classical.choose (graph2 t)
noncomputable def ctor3 (t : Tok) : Fm := Classical.choose (graph3 t)

theorem ctor1_wf (t : Tok) : (ctor1 t).WF := (Classical.choose_spec (graph1 t)).1
theorem ctor_wf (t : Tok) : (ctor t).WF := (Classical.choose_spec (graph2 t)).1
theorem ctor3_wf (t : Tok) : (ctor3 t).WF := (Classical.choose_spec (graph3 t)).1

theorem ctor1_fresh (t : Tok) {i : Nat} (h : i ≠ 2) (g : i ≠ 0) : (ctor1 t).Fresh i :=
  (Classical.choose_spec (graph1 t)).2.1 _ (by simp [args,h,g])

theorem ctor_fresh (t : Tok) {i : Nat} (h : i ≠ 2) (g : i ≠ 3) (f : i ≠ 0) :
    (ctor t).Fresh i :=
  (Classical.choose_spec (graph2 t)).2.1 _ (by simp [args,h,g,f])

theorem ctor3_fresh (t : Tok) {i : Nat} (h : i ≠ 2) (g : i ≠ 3) (f : i ≠ 4)
    (e : i ≠ 0) : (ctor3 t).Fresh i :=
  (Classical.choose_spec (graph3 t)).2.1 _ (by simp [args,h,g,f,e])

theorem sat_ctor1 (m : Model) (σ : Val m.D) (t : Tok) :
    m.M.sat σ (ctor1 t) ↔ ∃ a : m.R.Word, a.code = σ 2 ∧ (m.R.word [t] ⋄ a).code = σ 0 :=
  (Classical.choose_spec (graph1 t)).2.2 _ _ σ (fun _ _ => rfl)

theorem sat_ctor (m : Model) (σ : Val m.D) (t : Tok) :
    m.M.sat σ (ctor t) ↔ ∃ a b : m.R.Word, a.code = σ 2 ∧ b.code = σ 3 ∧
      (m.R.word [t] ⋄ a ⋄ b).code = σ 0 :=
  (Classical.choose_spec (graph2 t)).2.2 _ _ σ (fun _ _ => rfl)

theorem sat_ctor3 (m : Model) (σ : Val m.D) (t : Tok) :
    m.M.sat σ (ctor3 t) ↔ ∃ a b c : m.R.Word, a.code = σ 2 ∧ b.code = σ 3 ∧
      c.code = σ 4 ∧ (m.R.word [t] ⋄ a ⋄ b ⋄ c).code = σ 0 :=
  (Classical.choose_spec (graph3 t)).2.2 _ _ σ (fun _ _ => rfl)

end SIT.Aux
