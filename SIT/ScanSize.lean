import SIT.ScanPairs

/-!
# Polynomial storage for the count-by-pairs table

The exponent in the cap is an external constant. All inequalities use
multiplication and order in the given model. No internal length function
or internal exponentiation is needed.
-/

namespace SIT.Scan
open Semantics.RingOps
open Param (Model)
variable {m : Model} {x y z a k t c d : m.R.Word}

/-- Fixed iteration of multiplication, indexed by a standard natural. -/
def power (m : Model) (v : m.D) : Nat → m.D
  | 0 => m.R.emb 1
  | n+1 => m.R.mulFn (power m v n) v

def cap (x : m.R.Word) : m.D := m.R.mulFn (m.R.emb 256) (power m x.scale 12)

def Small (x k : m.R.Word) : Prop :=
  (x = (m.R.stream m.ind).empty ∧ k = (m.R.stream m.ind).empty) ∨
    m.M.le (m.R.mulFn k.scale (m.R.emb 16)) (sq x)

theorem power_mono {u v : m.D} (h : m.M.le u v) (n : Nat) :
    m.M.le (power m u n) (power m v n) := by
  induction n with
  | zero => exact m.R.refl _
  | succ n ih => exact m.R.mul_le_mul ih h

theorem power_one (m : Model) (n : Nat) : power m (m.R.emb 1) n = m.R.emb 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,m.R.mul_one,ih]

theorem power_double (m : Model) (v : m.D) (n : Nat) :
    power m v (2*n) = power m (m.R.mulFn v v) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, power, power, ih, m.R.mul_assoc]
    rfl

theorem cap_mono (h : m.M.le x.scale y.scale) : m.M.le (cap x) (cap y) :=
  m.R.mul_le_mul_left _ (power_mono h _)

theorem cap_empty (m : Model) : cap (m.R.stream m.ind).empty = m.R.emb 256 := by
  change m.R.mulFn _ (power m (m.R.emb 1) 12) = _
  rw [power_one,m.R.mul_one]

theorem sq_empty (m : Model) : sq (m.R.stream m.ind).empty = m.R.emb 1 :=
  m.R.one_mul _

theorem Small.le (h : Small x k) : m.M.le k.scale (sq x) := by
  rcases h with ⟨rfl,rfl⟩ | h
  · rw [sq_empty]
    exact m.R.refl _
  · exact m.R.trans (m.R.le_mul_of_pos_right _
      ((m.R.lt_emb 0 16).mpr (by decide))) h

private theorem rearrange (m : Model) (r s u v : m.D) :
    m.R.mulFn (m.R.mulFn r s) (m.R.mulFn u v) =
    m.R.mulFn (m.R.mulFn r u) (m.R.mulFn s v) := by
  rw [m.R.mul_assoc,← m.R.mul_assoc s,m.R.mul_comm s u,m.R.mul_assoc u,m.R.mul_assoc]

theorem small_step (hx : x ≠ (m.R.stream m.ind).empty)
    (hy : sq y = z.scale) (he : x = z ⋄ a)
    (_ha : a = (m.R.stream m.ind).empty ∨ One a)
    (ht : Small y t)
    (hk : k.scale = m.R.mulFn (m.R.mulFn (sq t) c.scale) d.scale)
    (hc : m.M.le c.scale (m.R.emb 16))
    (hc0 : y = (m.R.stream m.ind).empty → c.scale = m.R.emb 1)
    (hd : m.M.le d.scale a.scale) : Small x k := by
  right
  rcases ht with ⟨hy0,ht0⟩|ht
  · have hs := hc0 hy0
    rw [hk,hs,ht0,sq_empty,m.R.mul_one,m.R.one_mul]
    exact m.R.mul_le_mul (m.R.trans hd (by rw [he]; exact Word.right_le_cat_scale m.ind _ _))
      (m.R.radix_least x.radix (mt (Word.eq_empty x).mpr hx))
  · have ht2 := m.R.mul_le_mul ht ht
    rw [hy,rearrange] at ht2
    have hz : m.M.le
        (m.R.mulFn (m.R.mulFn (sq t) c.scale) (m.R.emb 16)) (sq z) := by
      rw [m.R.mul_assoc]
      exact m.R.trans (m.R.mul_le_mul_left _ (m.R.mul_le_mul_right _ hc)) ht2
    have hd2 := m.R.trans hd
      (m.R.le_mul_of_pos_right a.scale ((m.R.pos_iff _).mpr a.scale_ne))
    rw [hk,m.R.mul_assoc _ d.scale,m.R.mul_comm d.scale,← m.R.mul_assoc,he]
    unfold sq
    rw [scaleJoin,rearrange]
    exact m.R.mul_le_mul hz hd2

theorem cap_step (hx : x ≠ (m.R.stream m.ind).empty)
    (hy : m.M.le (sq y) x.scale) (hk : Small x k) :
    m.M.le (m.R.mulFn (m.R.mulFn (m.R.mulFn (m.R.mulFn (cap y) k.scale) (m.R.emb 16))
      x.scale) (m.R.emb 16)) (cap x) := by
  have h16 := m.R.radix_least x.radix (mt (Word.eq_empty x).mpr hx)
  have hcap : m.M.le (cap y) (m.R.mulFn (m.R.emb 256) (power m x.scale 6)) := by
    unfold cap
    rw [show 12 = 2*6 from rfl,power_double]
    exact m.R.mul_le_mul_left _ (power_mono hy _)
  have ht := m.R.mul_le_mul (m.R.mul_le_mul
    (m.R.mul_le_mul (m.R.mul_le_mul hcap hk.le) h16) (m.R.refl x.scale)) h16
  apply m.R.trans ht
  unfold cap sq
  rw [← m.R.mul_assoc (m.R.mulFn (m.R.emb 256) _)]
  have hle := m.R.mul_le_mul_left (m.R.emb 256)
    (m.R.le_mul_of_pos_right (power m x.scale 11) ((m.R.pos_iff _).mpr x.scale_ne))
  simp only [m.R.mul_assoc]
  simpa only [power,m.R.mul_assoc] using hle

end SIT.Scan
