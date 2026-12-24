import SIT.Combine
import SIT.Header

/-!
# Bounded arithmetic relations for the proof alphabet

Divisor tests identify powers of two. A congruence selects the powers of
sixteen among them. This gives arithmetic tests for the sentinel bit of a
packed word, concatenation of two packed words, and unary variable names.
All quantifiers in the numerical relations are explicitly bounded.
-/

namespace SIT.StringArithmetic
open Words

def Pow2 (n : Nat) : Prop :=
  0 < n ∧ ∀ d ≤ n, (∃ q ≤ n, n = d * q) → d = 1 ∨ ∃ t ≤ n, d = 2 * t

def Pow16 (h : Nat) : Prop :=
  Pow2 h ∧ ∃ k ≤ h, h = 1 + 15 * k

private theorem pow2_sound {n : Nat} (h : Pow2 n) : ∃ k, n = 2 ^ k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨hn, hd⟩ := h
    rcases hd n (Nat.le_refl _) ⟨1, hn, by simp⟩ with h₁ | ⟨u, _, hu⟩
    · exact ⟨0, h₁⟩
    · have hsmall : u < n := by omega
      have hp : Pow2 u := by
        refine ⟨by omega, ?_⟩
        rintro d hdu ⟨q, hqu, he⟩
        have hq : n = d * (2 * q) := by rw [hu, he, Nat.mul_left_comm]
        rcases hd d (by omega) ⟨2 * q, by omega, hq⟩ with hd1 | ⟨t, _, ht⟩
        · exact Or.inl hd1
        · exact Or.inr ⟨t, by omega, ht⟩
      obtain ⟨k, hk⟩ := ih u hsmall hp
      exact ⟨k + 1, by rw [hu, hk, Nat.pow_succ']⟩

theorem pow2_iff (n : Nat) : Pow2 n ↔ ∃ k, n = 2 ^ k := by
  refine ⟨pow2_sound, ?_⟩
  rintro ⟨k, rfl⟩
  have hk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  refine ⟨hk, ?_⟩
  rintro d hd ⟨q, _, hq⟩
  have he : d ∣ 2 ^ k := ⟨q, hq⟩
  have hp := Nat.pos_of_dvd_of_pos he hk
  have hm : Header.Mark 2 (2 ^ k) d := ⟨he, d - 1, by omega⟩
  obtain ⟨j, _, hj⟩ := (Header.mark_iff (k := 1) (n := k) (by decide)).mp hm
  change d = 2 ^ j at hj
  cases j with
  | zero => exact Or.inl hj
  | succ j =>
    rw [Nat.pow_succ'] at hj
    exact Or.inr ⟨2 ^ j, by omega, hj⟩

theorem pow16_iff (h : Nat) : Pow16 h ↔ ∃ k, h = 16 ^ k := by
  constructor
  · rintro ⟨hh, u, _, hu⟩
    obtain ⟨j, hj⟩ := (pow2_iff _).mp hh
    have hd : h ∣ (2 ^ 4) ^ j := by
      rw [hj, ← Nat.pow_mul]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hm : Header.Mark (2 ^ 4) ((2 ^ 4) ^ j) h := ⟨hd, u, hu⟩
    obtain ⟨i, _, hi⟩ := (Header.mark_iff (by decide)).mp hm
    exact ⟨i, hi⟩
  · rintro ⟨k, rfl⟩
    refine ⟨(pow2_iff _).mpr ⟨4 * k, by rw [Nat.pow_mul]⟩, ?_⟩
    obtain ⟨u, hu⟩ := (Header.mark_pow (h := 16) (by decide) (Nat.le_refl k)).2
    change 16 ^ k = 1 + 15 * u at hu
    exact ⟨u, by omega, hu⟩

/-- The highest set bit is uniquely characterized by this interval. -/
theorem shift_iff {x s : Nat} (hx : 0 < x) :
    s = Combine.shift x ↔ Pow2 s ∧ s ≤ x ∧ x < s + s := by
  constructor
  · rintro rfl
    obtain ⟨i, _, hi, hl, hu⟩ := Combine.shift_spec hx
    exact ⟨(pow2_iff _).mpr ⟨i, hi⟩, hl, by omega⟩
  · rintro ⟨hs, hl, hu⟩
    obtain ⟨k, rfl⟩ := (pow2_iff _).mp hs
    have h₁ := (Nat.le_log2 (Nat.ne_of_gt hx)).mpr hl
    have h₂ : x.log2 < k + 1 := by
      rw [Nat.log2_lt (Nat.ne_of_gt hx), Nat.pow_succ]
      omega
    unfold Combine.shift
    rw [show x.log2 = k by omega]

def Cat (m x y z : Nat) : Prop :=
  ∃ s ≤ m, Pow2 s ∧ s ≤ x ∧ x < s + s ∧ z + s = x + s * y

/-- Both arguments of concatenation are positive for packed words. -/
theorem concat_iff {x y z m : Nat} (hx : 0 < x) (hy : 0 < y) (hm : x ≤ m) :
    Combine.concat x y = z ↔
      ∃ s ≤ m, Pow2 s ∧ s ≤ x ∧ x < s + s ∧ z + s = x + s * y := by
  have he : Combine.concat x y + Combine.shift x = x + Combine.shift x * y := by
    rw [Combine.concat, Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hy]
  constructor
  · rintro rfl
    obtain ⟨hp, hl, hu⟩ := (shift_iff hx).mp rfl
    exact ⟨_, Nat.le_trans hl hm, hp, hl, hu, he⟩
  · rintro ⟨s, _, hp, hl, hu, hz⟩
    rw [(shift_iff hx).mpr ⟨hp, hl, hu⟩] at hz
    exact Nat.add_right_cancel (he.trans hz.symm)

theorem cat_pack {s t : List Tok} {z m : Nat} (hm : pack s ≤ m) :
    Cat m (pack s) (pack t) z ↔ z = pack (s ++ t) := by
  rw [Cat, ← concat_iff (pack_pos s) (pack_pos t) hm, Combine.concat_pack, eq_comm]

/-- A variable consists of zero-valued ticks followed by digit 1.
The sentinel adds a further 16 units at that final place. -/
theorem pack_varWord (i : Nat) : pack (varWord i) = 17 * 16 ^ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [varWord, pack, digit, Nat.zero_add, ih, Nat.pow_succ', Nat.mul_left_comm]

def IsVar (v : Nat) : Prop :=
  ∃ s ≤ v, Pow16 s ∧ v = 17 * s

theorem isVar_iff (v : Nat) : IsVar v ↔ ∃ i, v = pack (varWord i) := by
  constructor
  · rintro ⟨s, _, hs, he⟩
    obtain ⟨i, rfl⟩ := (pow16_iff _).mp hs
    exact ⟨i, by rw [pack_varWord, he]⟩
  · rintro ⟨i, rfl⟩
    rw [pack_varWord]
    exact ⟨16 ^ i, by omega, (pow16_iff _).mpr ⟨i, rfl⟩, rfl⟩

/-! ## Ruling out malformed words

The top bit must occur at a four-bit boundary. A lower four-bit group
may have any of the fourteen token values, but neither reserved value.
-/

def IsWord (n : Nat) : Prop :=
  ∃ s ≤ n, Pow16 s ∧ n < s + s ∧
    ∀ p ≤ s, Pow16 p → p < s → ∃ d ≤ n, d ≤ 13 ∧ Header.Slot 16 n p d

private theorem digit_complete {d : Nat} (hd : d ≤ 13) : ∃ t : Tok, digit t = d := by
  have h : ∀ j : Fin 14, digit ((Decode.token j.val).getD .tick) = j.val := by decide
  exact ⟨_, h ⟨d, Nat.lt_succ_of_le hd⟩⟩

private theorem pack_of_digits {n k : Nat} (hl : 16 ^ k ≤ n) (hu : n < 16 ^ k + 16 ^ k)
    (digits : ∀ i < k, n / 16 ^ i % 16 ≤ 13) : ∃ u : List Tok, n = pack u := by
  induction k generalizing n with
  | zero =>
    refine ⟨[], ?_⟩
    simp only [Nat.pow_zero, pack] at *
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at hl hu
    have hlow : 16 ^ k ≤ n / 16 := (Nat.le_div_iff_mul_le (by decide)).mpr hl
    have hupp : n / 16 < 16 ^ k + 16 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.add_mul]
      exact hu
    have ds (i : Nat) (hi : i < k) : n / 16 / 16 ^ i % 16 ≤ 13 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact digits _ (Nat.succ_lt_succ hi)
    obtain ⟨u, e⟩ := ih hlow hupp ds
    have hfirst : n % 16 ≤ 13 := by simpa using digits 0 (Nat.succ_pos _)
    obtain ⟨t, ht⟩ := digit_complete hfirst
    exact ⟨t :: u, by rw [pack, ht, ← e, Nat.mod_add_div]⟩

theorem isWord_iff (n : Nat) : IsWord n ↔ ∃ u : List Tok, n = pack u := by
  constructor
  · rintro ⟨s, hl, hs, hu, h⟩
    obtain ⟨k, rfl⟩ := (pow16_iff _).mp hs
    apply pack_of_digits hl hu
    intro i hi
    have hp : 16 ^ i < 16 ^ k := (Nat.pow_lt_pow_iff_right (by decide)).mpr hi
    obtain ⟨d, _, hd, hslot⟩ := h _ (Nat.le_of_lt hp) ((pow16_iff _).mpr ⟨i, rfl⟩) hp
    rw [← (Header.slot_value (by decide) (Nat.pow_pos (by decide))).mp hslot]
    exact hd
  · rintro ⟨u, rfl⟩
    have hl := Header.scale_le u
    have hu := (pack_bounds u).2
    rw [Nat.pow_succ, Nat.pow_mul] at hu
    change pack u < 16 ^ u.length * 2 at hu
    refine ⟨16 ^ u.length, hl, (pow16_iff _).mpr ⟨u.length, rfl⟩, by omega, ?_⟩
    intro p _ hp hlt
    obtain ⟨i, rfl⟩ := (pow16_iff _).mp hp
    have hi := (Nat.pow_lt_pow_iff_right (by decide : 1 < 16)).mp hlt
    have hd := pack_digit u i hi
    have hb : digit u[i] ≤ pack u := by
      rw [← hd]
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
    exact ⟨_, hb, Nat.le_of_lt_succ (digit_lt _),
      (Header.slot_value (by decide) (Nat.pow_pos (by decide))).mpr hd.symm⟩

end SIT.StringArithmetic
