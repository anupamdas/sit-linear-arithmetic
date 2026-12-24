import SIT.FragMSPRec
import SIT.FragDefFun

/-!
# Bit arithmetic under rank-zero successor induction

All inductions here use open formulas in the functional language with MSP.
In particular, bit extensionality follows by propagating *inequality*
of shifted values forward, which avoids any strong induction on codes.
-/

namespace SIT.Sharp
open FragBuss Semantics
variable {D : Type} {R : Ops D} (H : R.Models 0) {x y i j n : D}

/-- Bit index zero is the least significant one. -/
def Bit (R : Ops D) (x j : D) : Prop :=
  R.msp x j = R.succ (R.add (R.msp x (R.succ j)) (R.msp x (R.succ j)))

include H

theorem len_zero_iff (x : D) : R.len x = R.zero ↔ x = R.zero := by
  simpa only [H.len_eq,H.emb_zero] using H.lenOps.zero_iff x

theorem len_succ_le (x : D) : R.le (R.len (R.succ x)) (R.succ (R.len x)) := by
  have h := H.lenOps.len_step_le x
  rw [H.add_eq,H.add_eq,H.emb_one] at h
  exact h

theorem len_le (x : D) : R.le (R.len x) x := by
  let a : Formula := .le (.len (.var 0)) (.var 0)
  have sat (i : D) : R.sat (set (fun _ => x) 0 i) a ↔ R.le (R.len i) i := Iff.rfl
  apply (sat x).mp
  apply H.ind a (by decide) 0 (fun _ => x)
  · rw [sat,H.len_zero]
    exact H.discrete.refl _
  intro j h
  exact (sat _).mpr (H.discrete.trans (len_succ_le H _) ((H.discrete.add_le _ _ R.one).mp
    ((sat _).mp h)))

theorem msp_cut : R.msp x j = R.zero ↔ R.le (R.len x) j := by
  constructor
  · intro z
    rcases (H.msp_iff ..).mpr z with ⟨⟨_,rfl,h⟩,_⟩|⟨u,h,_,_,_,hu⟩
    · exact h
    · rw [H.discrete.succ_zero,H.discrete.mul_comm,H.discrete.mul_one] at hu
      exact False.elim (hu h)
  · exact fun h => (H.msp_iff ..).mp (Or.inl ⟨⟨_,rfl,h⟩,rfl⟩)

theorem msp_le (x j : D) : R.le (R.msp x j) x :=
  Ops.Shift.bound H.discrete ((H.msp_iff ..).mpr rfl)

theorem msp_add (x i j : D) : R.msp x (R.add i j) = R.msp (R.msp x i) j := by
  let a : Formula := .eq (.msp (.var 1) (.add (.var 2) (.var 0))) (.msp (.msp (.var 1) (.var 2)) (.var 0))
  let σ : Val D := fun k => if k = 1 then x else i
  have sat (u : D) : R.sat (set σ 0 u) a ↔ R.msp x (R.add i u) = R.msp (R.msp x i) u := Iff.rfl
  apply (sat _).mp
  apply H.ind a (by decide) 0 σ
  · rw [sat,H.discrete.add_zero,H.toBasic.msp_zero]
  intro t h
  have e : R.add i (R.succ t) = R.succ (R.add i t) := (H.discrete.add_assoc ..).symm
  rw [sat,e,H.toBasic.msp_succ,H.toBasic.msp_succ,(sat t).mp h]

theorem msp_zero_left (j : D) : R.msp R.zero j = R.zero :=
  (msp_cut H).mpr (by rw [H.len_zero]; exact H.discrete.least _)

theorem bit_zero (j : D) : ¬ Bit R R.zero j := by
  unfold Bit
  rw [msp_zero_left H]
  exact fun h => H.discrete.succ_ne_zero _ h.symm

theorem bit_even : ¬ Bit R x j ↔
    R.msp x j = R.add (R.msp x (R.succ j)) (R.msp x (R.succ j)) := by
  constructor
  · intro h
    exact ((H.half_iff _ _).mp (H.toBasic.msp_succ x j)).resolve_right
      (fun e => h e.symm) |>.symm
  · intro e h
    exact H.discrete.succ_gt _ (by rw [h.symm.trans e]; exact H.discrete.refl _)

theorem bit_lt (h : Bit R x j) : ¬ R.le (R.len x) j := by
  intro le
  exact H.discrete.succ_ne_zero _ (h.symm.trans ((msp_cut H).mpr le))

theorem bit_step (e : Bit R x j ↔ Bit R y j)
    (h : R.msp x (R.succ j) = R.msp y (R.succ j)) : R.msp x j = R.msp y j := by
  by_cases b : Bit R x j
  · exact b.trans ((congrArg (fun t => R.succ (R.add t t)) h).trans (e.mp b).symm)
  exact ((bit_even H).mp b).trans
    ((congrArg (fun t => R.add t t) h).trans ((bit_even H).mp (mt e.mpr b)).symm)

theorem bit_ext (hx : R.le (R.len x) n) (hy : R.le (R.len y) n)
    (he : ∀ j, ¬ R.le n j → (Bit R x j ↔ Bit R y j)) : x = y := by
  apply Classical.byContradiction
  intro ne
  let a : Formula := .neg (.eq (.msp (.var 1) (.var 0)) (.msp (.var 2) (.var 0)))
  let σ : Val D := fun k => if k = 1 then x else y
  have sat (u : D) : R.sat (set σ 0 u) a ↔ R.msp x u ≠ R.msp y u := Iff.rfl
  have endEq (k : D) (le : R.le n k) : R.msp x k = R.msp y k :=
    ((msp_cut H).mpr (H.discrete.trans hx le)).trans
      ((msp_cut H).mpr (H.discrete.trans hy le)).symm
  apply (sat n).mp _ (endEq n (H.discrete.refl _))
  apply H.ind a (by decide) 0 σ
  · rw [sat,H.toBasic.msp_zero,H.toBasic.msp_zero]
    exact ne
  intro k h
  apply (sat _).mpr
  exact mt (bit_step H (he k (mt (endEq k) ((sat k).mp h)))) ((sat k).mp h)

end SIT.Sharp
