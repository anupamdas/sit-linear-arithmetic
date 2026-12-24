import SIT.Numeral
import SIT.Diagonal
import SIT.Coding

/-!
# A polynomial recurrence for the diagonal prefix

The numeral constructor wraps its predecessor in two fixed words. Keeping
the numerical payload and its base-16 shift as separate registers gives
updates using only additions, multiplications, and fixed constants.
-/

namespace SIT.Header
open Form Words

/-- The value of the sentinel, before removing it from a packed word. -/
def scale (s : List Tok) : Nat := 16 ^ s.length

def raw (s : List Tok) : Nat := pack s - scale s

theorem scale_le (s : List Tok) : scale s ≤ pack s := by
  have h := (pack_bounds s).1
  rw [Nat.pow_mul] at h
  exact h

theorem raw_add_scale (s : List Tok) : raw s + scale s = pack s :=
  Nat.sub_add_cancel (scale_le s)

theorem scale_append (s u : List Tok) : scale (s ++ u) = scale s * scale u := by
  simp only [scale, List.length_append, Nat.pow_add]

theorem raw_append (s u : List Tok) : raw (s ++ u) = raw s + scale s * raw u := by
  have h : pack (s ++ u) + scale s = pack s + scale s * pack u := pack_append s u
  rw [← raw_add_scale (s ++ u), ← raw_add_scale s, ← raw_add_scale u, scale_append,
    Nat.mul_add] at h
  omega

/-- The initial tokens of ∃x (A ∧ B) before the word of A. -/
private def front (x : Nat) : List Tok :=
  .neg :: .all :: (varWord x ++ [.neg, .neg, .imp])

private theorem word_ex_conj (x : Nat) (A B : Fm) :
    word (ex x (conj A B)) = front x ++ word A ++ (.neg :: word B) := by
  simp [ex, conj, word, front, List.append_assoc]

private def left : List Tok := front 1 ++ front 0
private def right : List Tok :=
  (.neg :: word (.atom (.succ 0 1))) ++ (.neg :: word (Form.eq 0 1))
private def before : List Tok := .all :: (varWord 4 ++ .imp :: front 0)
private def after : List Tok := .neg :: word (Form.eq 0 4)

private theorem core_word (n : Nat) :
    word (Numeral.core (n + 1)) = left ++ (word (Numeral.core n) ++ right) := by
  rw [Numeral.core, word_ex_conj, word_ex_conj]
  simp only [left, right, List.append_assoc]

private theorem header_word (d : Diagonal.Data) (hy : d.y = 4) (hn : d.num = Numeral.num)
    (n : Nat) : d.header n = before ++ (word (Numeral.core n) ++ after) := by
  simp [Diagonal.Data.header, hy, hn, Numeral.num, word_ex_conj, before, after,
    List.append_assoc]

/-! ## Register updates -/

def r (n : Nat) := raw (word (Numeral.core n))
def t (n : Nat) := scale (word (Numeral.core n))

def r0 : Nat := 19
def t0 : Nat := 256
def rA := raw left
def rB := scale left
def rC := raw right
def tC := scale right
def fA := raw before
def fB := scale before
def fC := raw after
def fD := scale after

def R (u v : Nat) := rA + rB * (u + v * rC)
def T (v : Nat) := rB * (v * tC)
def F (n u v : Nat) := fA + fB * (u + v * (fC + fD * n))

theorem r_zero : r 0 = r0 := by decide
theorem t_zero : t 0 = t0 := by decide

theorem r_succ (n : Nat) : r (n + 1) = R (r n) (t n) := by
  unfold r
  rw [core_word, raw_append, raw_append]
  rfl

theorem t_succ (n : Nat) : t (n + 1) = T (t n) := by
  unfold t
  rw [core_word, scale_append, scale_append]
  rfl

theorem applyCode_eq (d : Diagonal.Data) (hy : d.y = 4) (hn : d.num = Numeral.num)
    (n : Nat) : d.applyCode n = F n (r n) (t n) := by
  change pack (d.header n) + scale (d.header n) * n - scale (d.header n) = _
  rw [← raw_add_scale, Nat.add_right_comm, Nat.add_sub_cancel, header_word d hy hn,
    raw_append, raw_append, scale_append, scale_append]
  unfold F
  simp only [fA, fB, fC, fD, r, t, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-! ## Arithmetical access to a finite list of registers

For standard witnesses take h = 2^k and e = h^n. The divisors of e are
powers of two. Among them the congruence condition selects exactly the
places h^i for i ≤ n, without using an exponentiation symbol in Mark.
-/

def Mark (h e p : Nat) : Prop :=
  p ∣ e ∧ ∃ u, p = 1 + (h - 1) * u

def Slot (h table p d : Nat) : Prop :=
  d < h ∧ ∃ q ≤ table, ∃ r ≤ table, r < p ∧ table = (h*q+d)*p+r

theorem slot_value {h table p d : Nat} (hh : 0 < h) (hp : 0 < p) :
    Slot h table p d ↔ d = table / p % h := by
  constructor
  · rintro ⟨hd, q, _, u, _, hu, he⟩
    rw [he, Nat.mul_comm _ p, Nat.mul_add_div hp, Nat.div_eq_of_lt hu, Nat.add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  · rintro rfl
    refine ⟨Nat.mod_lt _ hh, table / p / h,
      Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _),
      table % p, Nat.mod_le _ _, Nat.mod_lt _ hp, ?_⟩
    rw [Nat.div_add_mod, Nat.mul_comm _ p, Nat.div_add_mod]

theorem slot_iff {k n i d : Nat} {f : Nat → Nat}
    (hf : ∀ j < n, f j < 2 ^ k) (hi : i < n) :
    Slot (2 ^ k) (Coding.pack k n f) ((2 ^ k) ^ i) d ↔ d = f i := by
  have hk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [slot_value hk (Nat.pow_pos hk)]
  exact congrArg (d = ·) (Coding.digit_pack hf i hi) |>.to_iff

private theorem even_factor {p q : Nat} (h : 2 ∣ p * q) : 2 ∣ p ∨ 2 ∣ q := by
  rcases Nat.mod_two_eq_zero_or_one p with hp | hp
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hp)
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hq)
  have hh := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod, hp, hq] at hh
  contradiction

private theorem divisor_two_pow {p n : Nat} (h : p ∣ 2 ^ n) : ∃ i, p = 2 ^ i := by
  induction n generalizing p with
  | zero => exact ⟨0, Nat.eq_one_of_dvd_one h⟩
  | succ n ih =>
    rw [Nat.pow_succ'] at h
    obtain ⟨q, he⟩ := h
    have h2 : 2 ∣ p * q := he ▸ Nat.dvd_mul_right 2 (2 ^ n)
    rcases even_factor h2 with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [Nat.mul_assoc] at he
      obtain ⟨i, rfl⟩ := ih ⟨q, Nat.mul_left_cancel (by decide : 0 < 2) he⟩
      exact ⟨i + 1, Nat.pow_succ'.symm⟩
    · rw [Nat.mul_left_comm p 2 x] at he
      exact ih ⟨x, Nat.mul_left_cancel (by decide : 0 < 2) he⟩

theorem mark_pow {h n i : Nat} (hh : 0 < h) (hi : i ≤ n) : Mark h (h ^ n) (h ^ i) := by
  refine ⟨Nat.pow_dvd_pow h hi, ?_⟩
  clear hi
  induction i with
  | zero => exact ⟨0, by simp⟩
  | succ i ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u + h ^ i, ?_⟩
    rw [Nat.pow_succ', Nat.mul_add, ← Nat.add_assoc, ← hu, Nat.add_comm,
      ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hh]

theorem mark_iff {k n p : Nat} (hk : 0 < k) :
    Mark (2 ^ k) ((2 ^ k) ^ n) p ↔ ∃ i ≤ n, p = (2 ^ k) ^ i := by
  have hk' : 1 < 2 ^ k := Nat.lt_of_le_of_lt hk Nat.lt_two_pow_self
  have hk0 : 0 < 2 ^ k := Nat.lt_trans (by decide) hk'
  constructor
  · induction n generalizing p with
    | zero =>
      rintro ⟨hd, _⟩
      exact ⟨0, Nat.le_refl _, Nat.eq_one_of_dvd_one hd⟩
    | succ n ih =>
      rintro ⟨hd, u, hu⟩
      by_cases hz : u = 0
      · exact ⟨0, Nat.zero_le _, by simpa [hz] using hu⟩
      have hlarge : 2 ^ k ≤ p := by
        have := Nat.le_mul_of_pos_right (2 ^ k - 1) (Nat.pos_of_ne_zero hz)
        omega
      have hp : 2 ^ k ∣ p := by
        rw [← Nat.pow_mul] at hd
        obtain ⟨j, rfl⟩ := divisor_two_pow hd
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mpr
          ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hlarge)
      obtain ⟨q, rfl⟩ := hp
      rw [Nat.pow_succ'] at hd
      have hqd := Nat.dvd_of_mul_dvd_mul_left hk0 hd
      have hq : 0 < q := Nat.pos_of_dvd_of_pos hqd (Nat.pow_pos hk0)
      have eq : (2 ^ k - 1) * q + q = 2 ^ k * q := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk0]
      have hqu : q = 1 + (2 ^ k - 1) * (u - q) := by
        rw [Nat.mul_sub]
        omega
      obtain ⟨i, hi, he⟩ := ih ⟨hqd, u - q, hqu⟩
      exact ⟨i + 1, Nat.succ_le_succ hi, by rw [he, Nat.pow_succ']⟩
  · rintro ⟨i, hi, rfl⟩
    exact mark_pow hk0 hi

end SIT.Header
