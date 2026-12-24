import SIT.Order
import SIT.Division

/-!
# Divisibility and powers of two in arbitrary models

A power of two is a nonzero element whose divisors other than one
are even. This definition applies outside the standard initial segment
without any operation of exponentiation.
-/

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D} (R : RingOps M) {a b c : D}

def Dvd (a b : D) : Prop := ∃ q, R.mulFn a q = b

abbrev Even (a : D) : Prop := R.Dvd (R.emb 2) a

def Pow (a : D) : Prop :=
  a ≠ R.emb 0 ∧ ∀ b, R.Dvd b a → b = R.emb 1 ∨ R.Dvd (R.emb 2) b

theorem dvd_refl (a : D) : R.Dvd a a := ⟨R.emb 1, R.mul_one a⟩

theorem dvd_one_left (a : D) : R.Dvd (R.emb 1) a := ⟨a, R.one_mul a⟩

theorem dvd_trans (h : R.Dvd a b) (k : R.Dvd b c) : R.Dvd a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := k
  exact ⟨R.mulFn x y, (R.mul_assoc _ _ _).symm⟩

theorem dvd_ne_zero (h : R.Dvd a b) (hb : b ≠ R.emb 0) : a ≠ R.emb 0 := by
  obtain ⟨q, rfl⟩ := h
  rintro rfl
  exact hb (R.zero_mul q)

theorem dvd_le (h : R.Dvd a b) (hb : b ≠ R.emb 0) : M.le a b := by
  have ha := R.dvd_ne_zero h hb
  obtain ⟨q, rfl⟩ := h
  have hq : q ≠ R.emb 0 := by
    rintro rfl
    exact hb (R.mul_zero a)
  have hm := (R.mul_le _ _ a ha).mpr ((R.one_le_iff q).mpr hq)
  rwa [R.one_mul, R.mul_comm q a] at hm

theorem dvd_one_iff (a : D) : R.Dvd a (R.emb 1) ↔ a = R.emb 1 := by
  constructor
  · intro h
    have unit : R.emb 1 ≠ R.emb 0 := fun e => absurd (R.inj e) (by decide)
    exact R.antisymm (R.dvd_le h unit) ((R.one_le_iff a).mpr (R.dvd_ne_zero h unit))
  · rintro rfl
    exact R.dvd_refl _

theorem pow_one : R.Pow (R.emb 1) :=
  ⟨fun e => absurd (R.inj e) (by decide), fun b hb => Or.inl ((R.dvd_one_iff b).mp hb)⟩

theorem pow_factor (ha : R.Pow a) (h : R.Dvd b a) : R.Pow b :=
  ⟨R.dvd_ne_zero h ha.1, fun d hd => ha.2 d (R.dvd_trans hd h)⟩

theorem pow_decomp (ha : R.Pow a) (ne : a ≠ R.emb 1) :
    ∃ b, a = R.mulFn (R.emb 2) b ∧ R.Pow b := by
  obtain ⟨b, hb⟩ := (ha.2 a (R.dvd_refl a)).resolve_left ne
  exact ⟨b, hb.symm, R.pow_factor ha ⟨R.emb 2, (R.mul_comm _ _).trans hb⟩⟩

/-- In the odd case division by two gives remainder one. -/
theorem odd_decomp (ind : M.Induction) (ha : ¬ R.Even a) :
    ∃ q, R.addFn (R.mulFn (R.emb 2) q) (R.emb 1) = a := by
  obtain ⟨q, r, hq, hr⟩ := R.mod_two ind a
  rw [R.mul_comm] at hq
  have hn : r ≠ R.emb 0 := by
    intro he
    rw [he, R.add_zero] at hq
    exact ha ⟨q, hq⟩
  have he := R.antisymm hr ((R.one_le_iff _).mpr hn)
  exact ⟨q, by rwa [← he]⟩

private theorem two_nz : R.emb 2 ≠ R.emb 0 := fun h => absurd (R.inj h) (by decide)

/-- If a product is even and its first factor is odd, the second factor
is even. In the equation 2(q b) + b = 2c, the order supplies the
difference between c and q b without introducing subtraction. -/
theorem even_of_even_mul (ind : M.Induction) (ha : ¬ R.Even a)
    (h : R.Even (R.mulFn a b)) : R.Even b := by
  obtain ⟨q, rfl⟩ := R.odd_decomp ind ha
  obtain ⟨c, hc⟩ := h
  rw [R.add_mul, R.one_mul, R.mul_assoc] at hc
  have hle : M.le (R.mulFn q b) c := by
    apply (R.mul_le_left _ _ _ R.two_nz).mp
    rw [hc]
    exact R.le_add_right _ _
  obtain ⟨d, hd⟩ := (R.le_iff _ _).mp hle
  rw [← hd, R.mul_add] at hc
  exact ⟨d, R.add_left_cancel hc⟩

theorem pow_double (ind : M.Induction) (ha : R.Pow a) :
    R.Pow (R.mulFn (R.emb 2) a) := by
  refine ⟨R.mul_ne_zero R.two_nz ha.1, ?_⟩
  rintro b ⟨c, hc⟩
  by_cases hb : R.Even b
  · exact Or.inr hb
  obtain ⟨d, hd⟩ := R.even_of_even_mul ind hb (b := c) ⟨a, hc.symm⟩
  rw [← hd, ← R.mul_assoc, R.mul_comm b (R.emb 2), R.mul_assoc] at hc
  exact ha.2 b ⟨d, R.mul_left_cancel R.two_nz hc⟩

theorem pow_standard (ind : M.Induction) (n : Nat) : R.Pow (R.emb (2 ^ n)) := by
  induction n with
  | zero => exact R.pow_one
  | succ n ih =>
    rw [Nat.pow_succ', ← R.mul_emb]
    exact R.pow_double ind ih

end SIT.Semantics.RingOps
