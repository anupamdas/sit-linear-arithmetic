import SIT.SharpBitBase

/-!
# Carry in a level-zero model

A zero bit before incrementing, or a one bit afterwards, blocks a
carry to every strictly higher index. The only induction needed here
is on a disjunction of open equations about two MSP values.
-/

namespace SIT.Sharp
open FragBuss Semantics
variable {D : Type} {R : Ops D} (H : R.Models 0)
include H

private theorem succ_double_succ (u : D) :
    R.succ (R.succ (R.add u u)) = R.add (R.succ u) (R.succ u) := by
  let d := H.discrete
  unfold Functional.Ops.succ
  rw [← d.add_assoc (R.add u R.one),d.add_assoc u R.one u,
    d.add_comm R.one u,← d.add_assoc]

private theorem half_incr (x : D) :
    R.half (R.succ x) = R.half x ∨
      R.half (R.succ x) = R.succ (R.half x) := by
  rcases (H.half_iff _ x).mp rfl with e|e
  · exact Or.inl ((H.half_iff _ _).mpr (Or.inr (congrArg R.succ e))).symm
  · exact Or.inr ((H.half_iff _ _).mpr (Or.inl
      ((succ_double_succ H _).symm.trans (congrArg R.succ e)))).symm

theorem msp_incr (x i : D) :
    R.msp (R.succ x) i = R.msp x i ∨
      R.msp (R.succ x) i = R.succ (R.msp x i) := by
  let a : Term := .msp (.succ (.var 1)) (.var 0)
  let b : Term := .msp (.var 1) (.var 0)
  let f : Formula := .imp (.neg (.eq a b)) (.eq a (.succ b))
  have read (j : D) : R.sat (set (fun _ => x) 0 j) f ↔
      (R.msp (R.succ x) j = R.msp x j ∨
        R.msp (R.succ x) j = R.succ (R.msp x j)) := by
    simp only [f,a,b,Ops.sat,Ops.eval,Semantics.set,show (1:Nat) ≠ 0 by decide,
      if_false,if_true]
    exact Classical.or_iff_not_imp_left.symm
  apply (read i).mp
  apply H.ind f (by decide) 0 (fun _ => x) _ _ i
  · exact (read _).mpr (Or.inr (by rw [H.toBasic.msp_zero,H.toBasic.msp_zero]))
  · intro j h
    apply (read _).mpr
    rw [H.toBasic.msp_succ,H.toBasic.msp_succ]
    rcases (read j).mp h with e|e
    · exact Or.inl (congrArg R.half e)
    · rw [e]
      exact half_incr H _

private theorem carry_stops {x i : D}
    (block : (¬ Bit R x i) ∨ Bit R (R.succ x) i) :
    R.msp (R.succ x) (R.succ i) = R.msp x (R.succ i) := by
  rcases msp_incr H x i with e|e
  · rw [H.toBasic.msp_succ,H.toBasic.msp_succ,e]
  by_cases h : Bit R x i
  · have o := block.resolve_left (fun n => n h)
    apply False.elim
    apply (bit_even H).mpr _ o
    change R.msp x i = R.succ (R.add (R.msp x (R.succ i)) (R.msp x (R.succ i))) at h
    rw [H.toBasic.msp_succ (R.succ x),e,h,succ_double_succ H]
    have v (z : D) : R.half (R.add z z) = z :=
      ((H.half_iff z _).mpr (Or.inl rfl)).symm
    rw [v]
  · rw [H.toBasic.msp_succ (R.succ x),e,(bit_even H).mp h]
    exact ((H.half_iff _ _).mpr (Or.inr rfl)).symm

theorem msp_carry_stops {x i j : D}
    (block : (¬ Bit R x i) ∨ Bit R (R.succ x) i) (lt : ¬ R.le j i) :
    R.msp (R.succ x) j = R.msp x j := by
  obtain ⟨u,rfl⟩ := (H.discrete.le_iff _ _).mp (H.discrete.discrete lt)
  rw [msp_add H,msp_add H,carry_stops H block]

theorem bit_carry_stops {x i j : D}
    (block : (¬ Bit R x i) ∨ Bit R (R.succ x) i) (lt : ¬ R.le j i) :
    Bit R (R.succ x) j ↔ Bit R x j := by
  have he := msp_carry_stops H block lt
  unfold Bit
  rw [H.toBasic.msp_succ,H.toBasic.msp_succ,he]

end SIT.Sharp
