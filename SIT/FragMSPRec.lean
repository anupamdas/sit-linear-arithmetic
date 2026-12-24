import SIT.FragMSPConservative

/-!
# The usual recursive specification of most significant part

The quotient graph implies the two recursion equations even before
induction. For the converse, positive induction compares the supplied
operation with the unique old-language graph. The comparison formula
binds the output below the input, a fact known for the graph.
-/
namespace SIT.FragBuss.Ops
open Semantics
variable {D : Type} {R : Ops D} {i : Nat}

def ShiftRec (R : Ops D) : Prop :=
  (∀ x, R.msp x R.zero = x) ∧
  (∀ x y, R.msp x (R.succ y) = R.half (R.msp x y))

namespace Basic
variable (h : R.Basic)
include h

theorem msp_zero (x : D) : R.msp x R.zero = x := by
  let d := h.discrete
  apply (h.msp_iff ..).mp
  by_cases e : x = R.zero
  · exact Or.inl ⟨⟨_,rfl,by rw [e,h.len_zero]; exact d.refl _⟩,e⟩
  refine Or.inr ⟨R.zero,by rw [d.succ_zero]; exact d.one_le e,h.len_zero,?_,?_,?_⟩
  · dsimp only; rw [d.succ_zero,h.len_one]
  · rw [d.succ_zero,d.mul_one]; exact d.refl _
  · rw [d.succ_zero,d.mul_one]; exact d.succ_gt _

private theorem double (u : D) :
    R.succ (R.succ (R.add u u)) = R.add (R.succ u) (R.succ u) := by
  unfold Functional.Ops.succ
  rw [← h.discrete.add_assoc (R.add u R.one),h.discrete.add_assoc u R.one u,
    h.discrete.add_comm R.one u,← h.discrete.add_assoc]

private theorem half_interval {x p q : D}
    (a : R.le (R.mul q p) x) (b : ¬ R.le (R.mul (R.succ q) p) x) :
    R.le (R.mul (R.half q) (R.add p p)) x ∧
    ¬ R.le (R.mul (R.succ (R.half q)) (R.add p p)) x := by
  let d := h.discrete
  let k := R.half q
  have adj (z : D) : R.le z (R.succ z) := (d.le_iff _ _).mpr ⟨R.one,rfl⟩
  have e : R.le (R.add k k) q ∧ R.le (R.succ q) (R.add (R.succ k) (R.succ k)) := by
    rw [← h.double]
    rcases (h.half_iff k q).mp rfl with e|e
    · exact ⟨by rw [e]; exact d.refl _,by rw [e]; exact adj _⟩
    · exact ⟨by rw [← e]; exact adj _,by rw [e]; exact d.refl _⟩
  have eq (z : D) : R.mul z (R.add p p) = R.mul (R.add z z) p := by
    rw [d.mul_comm (R.add z z),d.mul_add,d.mul_add,d.mul_comm p]
  rw [eq,eq]
  exact ⟨d.trans (d.mul_mono p e.1) a,fun f => b (d.trans (d.mul_mono p e.2) f)⟩

theorem msp_succ (x y : D) : R.msp x (R.succ y) = R.half (R.msp x y) := by
  let d := h.discrete
  apply (h.msp_iff ..).mp
  rcases (h.msp_iff x y _).mpr rfl with ⟨⟨n,e,g⟩,q⟩|⟨u,_,a,b,l,k⟩
  · refine Or.inl ⟨⟨n,e,d.trans g ((d.le_iff _ _).mpr ⟨R.one,rfl⟩)⟩,?_⟩
    exact ((h.half_iff _ _).mpr (Or.inl ((d.add_zero _).trans q.symm))).symm
  · let z := R.succ (R.add u u)
    have e : R.len z = R.succ y := (h.len_odd u).trans (congrArg R.succ a)
    have c : R.succ z = R.add (R.succ u) (R.succ u) := h.double _
    have v := h.half_interval l k
    rw [← c] at v
    by_cases le : R.le x z
    · refine Or.inl ⟨⟨_,rfl,e ▸ h.len_mono le⟩,?_⟩
      apply Classical.byContradiction
      intro nz
      have o := d.mul_mono (R.succ z) (d.one_le nz)
      rw [d.mul_comm R.one,d.mul_one] at o
      exact d.succ_gt _ (d.trans o (d.trans v.1 le))
    · refine Or.inr ⟨z,d.discrete le,e,?_,v⟩
      dsimp only; rw [c,h.len_even _ (d.succ_ne_zero _),b]

theorem shiftRec : R.ShiftRec := ⟨h.msp_zero,h.msp_succ⟩

end Basic

/-- Compare the supplied function with the old bounded graph in a single
Σᵇ₁ induction. No parameter for the other function is added to the language. -/
theorem ShiftRec.models (rec : R.ShiftRec) (h : R.PlainRecursion) (hi : 1 ≤ i)
    (ind : R.Induction i) : R.Models i := by
  obtain ⟨f,g,_⟩ := h.unique_expansion hi (fun a _ => ind a)
  let m : Elim.Base := ⟨D,R.withMSP f,g.toBasic⟩
  obtain ⟨b,old,t,s⟩ := Elim.graph_rep (i := 1) (x := 1) (y := 0) (q := 2) (u := 3)
    (by decide) (by decide) (by decide) (by decide)
  let c : Formula := .eq (.msp (.var 1) (.var 0)) (.var 2)
  let a : Formula := .bex 2 (.var 1) (.neg (.imp c (.neg b)))
  have ok : a.test 1 = true := by
    obtain ⟨hb,rb⟩ := Formula.test_iff.mp t
    exact Formula.test_iff.mpr ⟨by simp [a,c,Formula.bounded,Term.omits,hb],
      Nat.max_le.mpr ⟨Nat.le_refl _,Nat.max_le.mpr ⟨Nat.zero_le _,rb⟩⟩⟩
  have cmp (σ : Val D) : R.sat σ b ↔ f (σ 1) (σ 0) = σ 2 :=
    (R.sat_plain f σ old).symm.trans (s m σ)
  have eq (x y : D) : R.sat (set (fun _ => x) 0 y) a ↔ R.msp x y = f x y := by
    simp [a,c,Ops.sat,Ops.eval,Semantics.set,cmp,Classical.not_imp]
    have le : R.le (f x y) x := Shift.bound g.discrete ((g.msp_iff x y _).mpr rfl)
    exact fun _ => le
  have ef : R.msp = f := by
    funext x y
    apply (eq x y).mp
    apply ind a (Formula.mono hi ok) 0 (fun _ => x)
    · exact (eq _ _).mpr ((rec.1 _).trans (g.toBasic.msp_zero _).symm)
    · intro z hz
      apply (eq _ _).mpr
      rw [rec.2,(eq _ _).mp hz]
      exact (g.toBasic.msp_succ _ _).symm
  rw [← ef] at g
  exact g

theorem models_iff_shiftRec (hi : 1 ≤ i) :
    R.Models i ↔ R.PlainRecursion ∧ R.ShiftRec ∧ R.Induction i :=
  ⟨fun g => ⟨((models_iff_recursion hi).mp g).1.toPlainRecursion,g.toBasic.shiftRec,g.ind⟩,
    fun e => e.2.1.models e.1 hi e.2.2⟩

end SIT.FragBuss.Ops
