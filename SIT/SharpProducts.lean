import SIT.SharpBitBase

/-!
# Length estimates without existential induction

At shift j, the values yⱼ and yⱼ+1 bound the two sides of the interval
that contains the true scaled argument. Working backward by ordinary
induction on an open counterexample gives the lower and upper product
estimates. No sequence of powers or products is quantified in the induction.
-/

namespace SIT.Sharp
open FragBuss Semantics
variable {D : Type} {R : Ops D} (H : R.Models 0) {x y i j n : D}
include H

private theorem swap_succ (x i : D) :
    R.add (R.succ x) i = R.add x (R.succ i) := by
  unfold Functional.Ops.succ
  rw [H.discrete.add_assoc,H.discrete.add_comm R.one i]

theorem len_half (hx : x ≠ R.zero) : R.succ (R.len (R.half x)) = R.len x := by
  rcases (H.half_iff _ x).mp rfl with h|h
  · have ne : R.half x ≠ R.zero := by
      intro e
      rw [e,H.discrete.add_zero] at h
      exact hx h.symm
    exact (H.len_even _ ne).symm.trans (congrArg R.len h)
  exact (H.len_odd _).symm.trans (congrArg R.len h)

theorem len_msp (h : R.le i (R.len x)) :
    R.add (R.len (R.msp x i)) i = R.len x := by
  let a : Formula := .imp (.le (.var 0) (.len (.var 1)))
    (.eq (.add (.len (.msp (.var 1) (.var 0))) (.var 0)) (.len (.var 1)))
  have sat (j : D) : R.sat (set (fun _ => x) 0 j) a ↔
      (R.le j (R.len x) → R.add (R.len (R.msp x j)) j = R.len x) := Iff.rfl
  apply (sat i).mp _ h
  apply H.ind a (by decide) 0 (fun _ => x)
  · rw [sat,H.toBasic.msp_zero,H.discrete.add_zero]
    exact fun _ => rfl
  intro j hj
  apply (sat _).mpr
  intro le
  have ne : R.msp x j ≠ R.zero :=
    fun eq => H.discrete.succ_gt _ (H.discrete.trans le ((msp_cut H).mp eq))
  rw [← swap_succ H,H.toBasic.msp_succ,len_half H ne]
  exact (sat _).mp hj (H.discrete.trans ((H.discrete.le_iff ..).mpr ⟨_,rfl⟩) le)

theorem bit_msp (x i j : D) : Bit R (R.msp x i) j ↔ Bit R x (R.add i j) := by
  have e : R.add i (R.succ j) = R.succ (R.add i j) := (H.discrete.add_assoc ..).symm
  unfold Bit
  rw [← msp_add H,← msp_add H,e]

theorem bit_top (e : R.succ j = R.len x) : Bit R x j := by
  apply Classical.byContradiction
  intro ne
  have h := (bit_even H).mp ne
  rw [(msp_cut H (x := x) (j := R.succ j)).mpr (by rw [e]; exact H.discrete.refl _),H.discrete.add_zero] at h
  exact H.discrete.succ_gt j (e.symm ▸ (msp_cut H).mp h)

private theorem nonzero_mul (hx : x ≠ R.zero) (hy : y ≠ R.zero) :
    R.mul x y ≠ R.zero := by
  intro e
  have le : R.le (R.mul x y) (R.mul R.zero y) := by
    rw [e]
    exact H.discrete.least _
  exact hx (H.discrete.antisymm (H.discrete.mul_reflect hy le) (H.discrete.least _))

private theorem mono (x : D) (le : R.le i j) : R.le (R.mul x i) (R.mul x j) := by
  rw [H.discrete.mul_comm x i,H.discrete.mul_comm x j]
  exact H.discrete.mul_mono _ le

private theorem double_lo (y i : D) :
    R.le (R.add (R.msp y (R.succ i)) (R.msp y (R.succ i))) (R.msp y i) := by
  rcases (H.half_iff _ _).mp (H.toBasic.msp_succ y i) with h|h
  · rw [h]
    exact H.discrete.refl _
  exact (H.discrete.le_iff ..).mpr ⟨_,h⟩

private theorem double_hi (y i : D) :
    R.le (R.succ (R.msp y i)) (R.add (R.succ (R.msp y (R.succ i))) (R.succ (R.msp y (R.succ i)))) := by
  let z := R.msp y (R.succ i)
  have dbl : R.add (R.succ z) (R.succ z) = R.succ (R.succ (R.add z z)) := by
    rw [swap_succ H]
    unfold Functional.Ops.succ
    simp only [H.discrete.add_assoc]
  rw [dbl]
  apply (H.discrete.add_le _ _ R.one).mp
  rcases (H.half_iff _ _).mp (H.toBasic.msp_succ y i) with h|h
  · rw [← h]
    exact (H.discrete.le_iff ..).mpr ⟨_,rfl⟩
  rw [← h]
  exact H.discrete.refl _

theorem len_mul_hi (x y : D) :
    R.le (R.len (R.mul x y)) (R.add (R.len x) (R.len y)) := by
  by_cases hx : x = R.zero
  · rw [hx,H.discrete.mul_comm,H.discrete.mul_zero,H.len_zero]
    exact H.discrete.least _
  let a : Formula := .neg (.le (.add (.len (.mul (.var 1) (.succ (.msp (.var 2) (.var 0))))) (.var 0))
    (.add (.len (.var 1)) (.len (.var 2))))
  let σ : Val D := fun i => if i = 1 then x else y
  have sat (i : D) : R.sat (set σ 0 i) a ↔
      ¬ R.le (R.add (R.len (R.mul x (R.succ (R.msp y i)))) i) (R.add (R.len x) (R.len y)) := Iff.rfl
  apply Classical.byContradiction
  intro bad
  have top : R.msp y (R.len y) = R.zero := (msp_cut H).mpr (H.discrete.refl _)
  apply (sat (R.len y)).mp _ (by rw [top,H.discrete.succ_zero,H.discrete.mul_one]; exact H.discrete.refl _)
  apply H.ind a (by decide) 0 σ
  · rw [sat,H.toBasic.msp_zero,H.discrete.add_zero]
    intro le
    exact bad (H.discrete.trans (H.len_mono (mono H _ ((H.discrete.le_iff ..).mpr ⟨_,rfl⟩))) le)
  intro i ih
  apply (sat _).mpr
  intro le
  apply (sat _).mp ih
  apply H.discrete.trans ((H.discrete.add_le _ _ i).mp (H.len_mono (mono H x (double_hi H y i))))
  rw [H.discrete.mul_add,H.len_even _ (nonzero_mul H hx (H.discrete.succ_ne_zero _)),swap_succ H]
  exact le

theorem len_mul_lo (hx : x ≠ R.zero) (hy : y ≠ R.zero) :
    R.le (R.add (R.len x) (R.len y)) (R.succ (R.len (R.mul x y))) := by
  let a : Formula := .neg (.le (.add (.len (.var 1)) (.len (.var 2)))
    (.succ (.add (.len (.mul (.var 1) (.msp (.var 2) (.var 0)))) (.var 0))))
  let σ : Val D := fun i => if i = 1 then x else y
  have sat (i : D) : R.sat (set σ 0 i) a ↔
      ¬ R.le (R.add (R.len x) (R.len y)) (R.succ (R.add (R.len (R.mul x (R.msp y i))) i)) := Iff.rfl
  obtain ⟨k,hk⟩ := H.discrete.predecessor (mt (len_zero_iff H _).mp hy)
  have top : R.msp y k = R.one := by
    have e := bit_top H hk
    unfold Bit at e
    rw [(msp_cut H (x := y) (j := R.succ k)).mpr (by rw [hk]; exact H.discrete.refl _),H.discrete.add_zero,H.discrete.succ_zero] at e
    exact e
  apply Classical.byContradiction
  intro bad
  have base : R.le (R.add (R.len x) (R.len y)) (R.succ (R.add (R.len (R.mul x (R.msp y k))) k)) := by
    rw [top,H.discrete.mul_one,← hk]
    unfold Functional.Ops.succ
    rw [H.discrete.add_assoc]
    exact H.discrete.refl _
  let q : Formula := .imp (.neg (.eq (.msp (.var 2) (.var 0)) .zero)) a
  have read (i : D) : R.sat (set σ 0 i) q ↔
      (R.msp y i ≠ R.zero → R.sat (set σ 0 i) a) := Iff.rfl
  apply (sat k).mp ((read k).mp _ (by rw [top]; exact H.discrete.one_ne_zero)) base
  apply H.ind q (by decide) 0 σ
  · rw [read,sat,H.toBasic.msp_zero,H.discrete.add_zero]
    exact fun _ => bad
  intro i ih
  apply (read _).mpr
  intro e
  apply (sat _).mpr
  intro le
  have ne : R.msp y i ≠ R.zero := fun f => e ((msp_cut H).mpr
    (H.discrete.trans ((msp_cut H).mp f) ((H.discrete.le_iff ..).mpr ⟨_,rfl⟩)))
  apply (sat _).mp ((read i).mp ih ne)
  apply H.discrete.trans le
  apply (H.discrete.add_le _ _ R.one).mp
  rw [← swap_succ H,← H.len_even _ (nonzero_mul H hx e),← H.discrete.mul_add]
  exact (H.discrete.add_le _ _ _).mp (H.len_mono (mono H x (double_lo H y i)))

end SIT.Sharp
