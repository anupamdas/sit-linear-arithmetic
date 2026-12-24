import SIT.SharpCapacity
import SIT.SharpBudget

/-!
# Padding for a packed scan with a small index bound

Size the length parameter itself by truncation with MSP. This controls
the second length of the new parameter, and hence its field width, even
when many fields of the trace are scanned on the same tape.
-/
namespace SIT.Sharp.Budget
open FragBuss FragModal Semantics
variable {D : Type} {R : Ops D} (H : R.Models 0)
include H

theorem exact_pad (z : D) (c : Nat) :
    ∃ w, R.len w = R.mul (H.ring.emb c) (R.len z) := by
  let u := power H.ring (H.ring.addFn z (H.ring.emb 2)) (2*c)
  have h := H.discrete.trans (le_add H _ R.one) (capacity H z c)
  obtain ⟨j,hj⟩ := (H.discrete.le_iff _ _).mp h
  have jle : R.le j (R.len u) :=
    (H.discrete.le_iff _ _).mpr ⟨_,(H.discrete.add_comm _ _).trans hj⟩
  exact ⟨_,H.discrete.add_cancel ((len_msp H jle).trans hj.symm)⟩

theorem resize {z m : D} (hz : R.len z ≠ R.zero) {c : Nat} (hc : 1 ≤ c)
    (bound : R.le (R.mul m (R.len (R.len z))) (R.mul (H.ring.emb c) (R.len z))) :
    ∃ w a, R.le (R.len z) (R.len w) ∧ R.le m (R.len w) ∧
      R.le (R.mul m (R.len (R.len w))) (R.len a) := by
  obtain ⟨w,hw⟩ := exact_pad H z c
  have pos := H.discrete.one_le (mt (len_zero_iff H (R.len z)).mp hz)
  have cb := H.discrete.mul_mono (R.len z) (show R.le R.one (H.ring.emb c) by
    rw [← H.emb_one]
    exact (H.ring.le _ _).mpr hc)
  rw [H.discrete.mul_comm R.one,H.discrete.mul_one,← hw] at cb
  rw [← hw] at bound
  refine ⟨w,power H.ring (H.ring.addFn w (H.ring.emb 2)) (2*(c+1)),cb,div_bound H pos bound,?_⟩
  have wide : R.le (R.len (R.len w)) (R.mul (H.ring.emb (c+1)) (R.len (R.len z))) := by
    rw [hw]
    apply H.discrete.trans (len_mul_hi H _ _)
    rw [← H.ring.add_emb c 1,H.add_eq,H.emb_one,show R.add (H.ring.emb c) R.one = R.succ (H.ring.emb c) from rfl,succ_mul H]
    apply add_r H
    have cp := mul_l H (H.ring.emb c) pos
    rw [H.discrete.mul_one] at cp
    exact H.discrete.trans (len_le H _) cp
  have prod := mul_l H m wide
  rw [← H.discrete.mul_assoc,H.discrete.mul_comm m (H.ring.emb (c+1)),
    H.discrete.mul_assoc] at prod
  exact H.discrete.trans prod (H.discrete.trans (mul_l H _ bound)
    (H.discrete.trans (le_add H _ R.one) (capacity H w (c+1))))

/-- Each round contains two tables and three control fields. Padding
allows all round and field indices to remain sharply bounded. -/
theorem Block.pad {z b r J : D} (g : Block H (R.len z) b r)
    (hJ : R.le (R.mul J b) (R.len z)) :
    let width := R.succ (R.succ (R.succ (R.add J J)))
    let t := R.len (R.len z)
    ∃ z' a, R.le (R.len z) (R.len z') ∧ R.le t (R.len z') ∧
      R.le width (R.len z') ∧ R.le (R.mul t width) (R.len z') ∧
      R.le (R.mul (R.mul t width) (R.len (R.len z'))) (R.len a) := by
  let width := R.succ (R.succ (R.succ (R.add J J)))
  let t := R.len (R.len z)
  have nz : R.len z ≠ R.zero := by
    intro e
    have hz := H.discrete.trans g.pos g.fits
    rw [e] at hz
    exact H.discrete.one_ne_zero (H.discrete.antisymm hz (H.discrete.least _))
  have pos := H.discrete.one_le (mt (len_zero_iff H (R.len z)).mp nz)
  have h : R.mul t width = R.add (R.mul (H.ring.emb 2) (R.mul J t))
      (R.mul (H.ring.emb 3) t) := by
    have two := H.ring.two_mul (R.mul J t)
    rw [H.mul_eq,H.add_eq] at two
    have three : H.ring.emb 3 = R.add (R.add R.one R.one) R.one := by
      rw [← H.emb_one,← H.add_eq,← H.add_eq,H.ring.add_emb,H.ring.add_emb]
    rw [two,three,H.discrete.mul_comm (R.add _ _) t,H.discrete.mul_comm J t]
    unfold width Functional.Ops.succ
    simp only [H.discrete.mul_add,H.discrete.add_assoc]
  have bound := g.trace hJ 2 3
  dsimp only at bound
  change R.le (R.mul (R.add (R.mul (H.ring.emb 2) (R.mul J t)) (R.mul (H.ring.emb 3) t)) t) _ at bound
  rw [← h] at bound
  obtain ⟨w,a,hw,hm,ha⟩ := resize H nz (by decide : 1 ≤ (2+3)*(289*289)) bound
  have widthLe := div_bound H pos (H.discrete.mul_comm t width ▸ hm : R.le (R.mul width t) (R.len w))
  exact ⟨w,a,hw,H.discrete.trans (len_le H _) hw,widthLe,hm,ha⟩

end SIT.Sharp.Budget
