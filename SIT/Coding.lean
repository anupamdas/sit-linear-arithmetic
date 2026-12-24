import Std

/-!
# Counting bounded weights with short witnesses

For a word of length `n`, store the running totals at block boundaries in
one natural number. To check one adjacent pair of boundaries, quantify a
second natural number carrying the intermediate totals of that block.
The second witness is local to that check. The last block is padded with
zeros, and there is an extra zero block when the length is a multiple of
the block size.

The proofs here are in Lean over `Nat`. They establish size bounds and
correctness of the recurrences. They do not formalize the object theory's
bounded induction axioms or construct derivations in that theory.
-/

namespace SIT.Coding

/-! ## Packing fixed-width digits, least significant first -/

def pack (bits : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => f 0 + 2 ^ bits * pack bits k (fun i => f (i + 1))

def digit (bits code i : Nat) : Nat :=
  code / (2 ^ bits) ^ i % (2 ^ bits)

theorem pack_lt {bits k : Nat} {f : Nat → Nat} (hf : ∀ i < k, f i < 2 ^ bits) :
    pack bits k f < 2 ^ (k * bits) := by
  induction k generalizing f with
  | zero => simp [pack]
  | succ k ih =>
    have h := ih (f := fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
    have hm := Nat.mul_le_mul_left (2 ^ bits) (Nat.succ_le_of_lt h)
    have h0 := hf 0 (by omega)
    rw [Nat.mul_succ] at hm
    rw [pack, Nat.succ_mul, Nat.add_comm (k * bits), Nat.pow_add]
    omega

theorem digit_pack {bits k : Nat} {f : Nat → Nat} (hf : ∀ i < k, f i < 2 ^ bits)
    (i : Nat) (hi : i < k) : digit bits (pack bits k f) i = f i := by
  induction k generalizing i f with
  | zero => omega
  | succ k ih =>
    have h0 := hf 0 (by omega)
    cases i with
    | zero =>
      simp [digit, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      have h := ih (f := fun j => f (j + 1)) (fun j hj => hf (j + 1) (by omega))
        i (by omega)
      unfold digit at h ⊢
      rw [pack, Nat.pow_succ (2 ^ bits), Nat.mul_comm ((2 ^ bits) ^ i),
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt h0, Nat.zero_add]
      exact h

/-- A length bound rules out hidden higher digits. -/
theorem digits_ext {bits k x y : Nat} (hx : x < 2 ^ (k * bits))
    (hy : y < 2 ^ (k * bits)) (h : ∀ i < k, digit bits x i = digit bits y i) : x = y := by
  induction k generalizing x y with
  | zero =>
    simp at hx hy
    omega
  | succ k ih =>
    have h0 : x % (2 ^ bits) = y % (2 ^ bits) := by
      simpa [digit] using h 0 (Nat.succ_pos _)
    have shrink (z : Nat) (hz : z < 2 ^ (k.succ * bits)) :
        z / (2 ^ bits) < 2 ^ (k * bits) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr
      simpa only [Nat.succ_mul, Nat.pow_add] using hz
    have htail : x / (2 ^ bits) = y / (2 ^ bits) := by
      apply ih (shrink x hx) (shrink y hy)
      intro i hi
      have hi' := h i.succ (Nat.succ_lt_succ hi)
      unfold digit at hi' ⊢
      rw [Nat.pow_succ (2 ^ bits), Nat.mul_comm ((2 ^ bits) ^ i)] at hi'
      simpa only [Nat.div_div_eq_div_mul] using hi'
    calc
      x = x % (2 ^ bits) + (2 ^ bits) * (x / (2 ^ bits)) := (Nat.mod_add_div _ _).symm
      _ = y % (2 ^ bits) + (2 ^ bits) * (y / (2 ^ bits)) := by rw [h0, htail]
      _ = y := Nat.mod_add_div _ _

/-! ## Layout and linear bit budgets -/

def blockSize (n : Nat) := (n + 1).log2 + 1
def blocks (n : Nat) := n / blockSize n + 1
def width (n K : Nat) := blockSize n + K
def budget (n K : Nat) := (5 + 2 * K) * (n + 1)

theorem blockSize_pos (n : Nat) : 0 < blockSize n := Nat.succ_pos _

theorem blockSize_le (n : Nat) : blockSize n ≤ n + 1 := by
  exact Nat.le_trans (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    (Nat.log2_self_le (Nat.succ_ne_zero n))

private theorem sq_le (d : Nat) : (d + 1) * (d + 1) ≤ 4 * 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    have h : d < 2 ^ d := Nat.lt_two_pow_self
    rw [Nat.succ_mul, Nat.mul_succ (d + 1), Nat.pow_succ]
    omega

theorem blockSize_sq_le (n : Nat) : blockSize n * blockSize n ≤ 4 * (n + 1) := by
  exact Nat.le_trans (sq_le _) (Nat.mul_le_mul_left 4 (Nat.log2_self_le (Nat.succ_ne_zero n)))

private theorem fits_budget {n K t : Nat} (ht : t ≤ 2 * (n + 1))
    (hb : t * blockSize n ≤ 5 * (n + 1)) : t * width n K ≤ budget n K := by
  have hk := Nat.mul_le_mul_right K ht
  rw [width, Nat.mul_add, budget, Nat.add_mul, Nat.mul_right_comm 2 K]
  exact Nat.add_le_add hb hk

theorem global_bits_le (n K : Nat) : (blocks n + 1) * width n K ≤ budget n K := by
  apply fits_budget
  · unfold blocks
    have := Nat.div_le_self n (blockSize n)
    omega
  · unfold blocks
    rw [Nat.succ_mul, Nat.succ_mul]
    have := Nat.div_mul_le_self n (blockSize n)
    have := blockSize_le n
    omega

theorem local_bits_le (n K : Nat) : (blockSize n + 1) * width n K ≤ budget n K := by
  have := blockSize_le n
  apply fits_budget
  · omega
  · rw [Nat.succ_mul]
    have := blockSize_sq_le n
    omega

/-! ## Prefix totals and the local checks -/

def prefixSum (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => prefixSum a i + a i

def total (n : Nat) (a : Nat → Nat) (i : Nat) := prefixSum a (min i n)

theorem total_zero (n : Nat) (a : Nat → Nat) : total n a 0 = 0 := by
  simp [total, prefixSum]

theorem total_step (n : Nat) (a : Nat → Nat) (i : Nat) :
    total n a (i + 1) = total n a i + (if i < n then a i else 0) := by
  unfold total
  by_cases h : i < n
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.le_of_lt h), if_pos h, prefixSum]
  · rw [Nat.min_eq_right (by omega : n ≤ i + 1), Nat.min_eq_right (by omega : n ≤ i),
      if_neg h, Nat.add_zero]

theorem prefixSum_le {n K : Nat} {a : Nat → Nat} (ha : ∀ i < n, a i ≤ K)
    (i : Nat) (hi : i ≤ n) : prefixSum a i ≤ i * K := by
  induction i with
  | zero => simp [prefixSum]
  | succ i ih =>
    rw [prefixSum, Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (ha i hi)

theorem total_fits {n K : Nat} {a : Nat → Nat} (ha : ∀ i < n, a i ≤ K)
    (i : Nat) : total n a i < 2 ^ width n K := by
  have hn : n < 2 ^ blockSize n := Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_log2_self
  have hk : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
  rw [width, Nat.pow_add]
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans (prefixSum_le ha _ (Nat.min_le_right i n))
      (Nat.mul_le_mul (Nat.min_le_right i n) hk))
    (Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by decide)))

/-- One local table starts and ends with the recorded boundary values.
Its intermediate counters are checked by additions and a zero-padding test. -/
structure LocalCheck (n K : Nat) (a : Nat → Nat) (g j t : Nat) : Prop where
  small : t < 2 ^ ((blockSize n + 1) * width n K)
  first : digit (width n K) t 0 = digit (width n K) g j
  last : digit (width n K) t (blockSize n) = digit (width n K) g (j + 1)
  step : ∀ i < blockSize n, digit (width n K) t (i + 1) =
    digit (width n K) t i + (if j * blockSize n + i < n then a (j * blockSize n + i) else 0)

/-- The order of the last two quantifiers permits a different temporary
table for every block. There is no code for a list of all local tables. -/
structure Checks (n K : Nat) (a : Nat → Nat) (g : Nat) : Prop where
  small : g < 2 ^ ((blocks n + 1) * width n K)
  first : digit (width n K) g 0 = 0
  each : ∀ j < blocks n, ∃ t, LocalCheck n K a g j t

theorem Checks.lt {n K g : Nat} {a : Nat → Nat} (h : Checks n K a g) :
    g < 2 ^ budget n K :=
  Nat.lt_of_lt_of_le h.small (Nat.pow_le_pow_right (by decide) (global_bits_le n K))

theorem LocalCheck.lt {n K g j t : Nat} {a : Nat → Nat} (h : LocalCheck n K a g j t) :
    t < 2 ^ budget n K :=
  Nat.lt_of_lt_of_le h.small (Nat.pow_le_pow_right (by decide) (local_bits_le n K))

def boundaries (n K : Nat) (a : Nat → Nat) : Nat :=
  pack (width n K) (blocks n + 1) (fun j => total n a (j * blockSize n))

def insideBlock (n K : Nat) (a : Nat → Nat) (j : Nat) : Nat :=
  pack (width n K) (blockSize n + 1) (fun i => total n a (j * blockSize n + i))

/-- Concrete witnesses exist for all lengths, including zero. -/
theorem boundaries_check (n K : Nat) (a : Nat → Nat) (ha : ∀ i < n, a i ≤ K) :
    Checks n K a (boundaries n K a) := by
  have gb : ∀ j ≤ blocks n, digit (width n K) (boundaries n K a) j =
      total n a (j * blockSize n) :=
    fun j hj => digit_pack (f := fun k => total n a (k * blockSize n))
      (fun _ _ => total_fits ha _) j (by omega)
  refine ⟨pack_lt (fun _ _ => total_fits ha _), ?_, ?_⟩
  · rw [gb 0 (Nat.zero_le _), Nat.zero_mul, total_zero]
  · intro j hj
    have lb : ∀ i ≤ blockSize n, digit (width n K) (insideBlock n K a j) i =
        total n a (j * blockSize n + i) :=
      fun i hi => digit_pack (f := fun k => total n a (j * blockSize n + k))
        (fun _ _ => total_fits ha _) i (by omega)
    refine ⟨insideBlock n K a j, pack_lt (fun _ _ => total_fits ha _), ?_, ?_, ?_⟩
    · rw [lb 0 (Nat.zero_le _), Nat.add_zero, gb j (Nat.le_of_lt hj)]
    · rw [lb _ (Nat.le_refl _), gb _ hj, Nat.succ_mul]
    · intro i hi
      rw [lb _ hi, lb i (Nat.le_of_lt hi), Nat.add_succ, total_step]

/-! ## Uniqueness from the checked recurrence -/

theorem LocalCheck.correct_from {n K g j t : Nat} {a : Nat → Nat}
    (h : LocalCheck n K a g j t)
    (hj : digit (width n K) g j = total n a (j * blockSize n))
    (i : Nat) (hi : i ≤ blockSize n) :
    digit (width n K) t i = total n a (j * blockSize n + i) := by
  induction i with
  | zero => rw [h.first, hj, Nat.add_zero]
  | succ i ih =>
    rw [h.step i hi, ih (Nat.le_of_lt hi), ← Nat.add_assoc, total_step]

theorem Checks.boundary {n K g : Nat} {a : Nat → Nat} (h : Checks n K a g)
    (j : Nat) (hj : j ≤ blocks n) :
    digit (width n K) g j = total n a (j * blockSize n) := by
  induction j with
  | zero => rw [h.first, Nat.zero_mul, total_zero]
  | succ j ih =>
    obtain ⟨t, ht⟩ := h.each j hj
    rw [← ht.last, ht.correct_from (ih (Nat.le_of_lt hj)) _ (Nat.le_refl _), Nat.succ_mul]

theorem Checks.entry {n K g j t : Nat} {a : Nat → Nat} (h : Checks n K a g)
    (hj : j < blocks n) (ht : LocalCheck n K a g j t)
    (i : Nat) (hi : i ≤ blockSize n) :
    digit (width n K) t i = total n a (j * blockSize n + i) :=
  ht.correct_from (h.boundary j (Nat.le_of_lt hj)) i hi

theorem entry_unique {n K g g' j t t' : Nat} {a : Nat → Nat}
    (h : Checks n K a g) (h' : Checks n K a g') (hj : j < blocks n)
    (ht : LocalCheck n K a g j t) (ht' : LocalCheck n K a g' j t')
    (i : Nat) (hi : i ≤ blockSize n) :
    digit (width n K) t i = digit (width n K) t' i :=
  (h.entry hj ht i hi).trans (h'.entry hj ht' i hi).symm

theorem Checks.unique {n K g g' : Nat} {a : Nat → Nat}
    (h : Checks n K a g) (h' : Checks n K a g') : g = g' := by
  apply digits_ext h.small h'.small
  intro j hj
  exact (h.boundary j (Nat.le_of_lt_succ hj)).trans
    (h'.boundary j (Nat.le_of_lt_succ hj)).symm

theorem local_unique {n K g g' j t t' : Nat} {a : Nat → Nat}
    (h : Checks n K a g) (h' : Checks n K a g') (hj : j < blocks n)
    (ht : LocalCheck n K a g j t) (ht' : LocalCheck n K a g' j t') : t = t' := by
  apply digits_ext ht.small ht'.small
  exact fun i hi => entry_unique h h' hj ht ht' i (Nat.le_of_lt_succ hi)

/-- Read the prefix ending just before position `i`. The one additional
block at exact multiples ensures that `i = n` uses the same indexing rule. -/
theorem Checks.query {n K g : Nat} {a : Nat → Nat} (h : Checks n K a g)
    (i : Nat) (hi : i ≤ n) :
    ∃ t < 2 ^ budget n K, LocalCheck n K a g (i / blockSize n) t ∧
      digit (width n K) t (i % blockSize n) = prefixSum a i := by
  have hj : i / blockSize n < blocks n := by
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le (blockSize_pos n)).mpr
      (Nat.le_trans (Nat.div_mul_le_self i _) hi)
  obtain ⟨t, ht⟩ := h.each _ hj
  refine ⟨t, ht.lt, ht, ?_⟩
  rw [h.entry hj ht _ (Nat.le_of_lt (Nat.mod_lt i (blockSize_pos n))),
    Nat.mul_comm (i / blockSize n), Nat.div_add_mod, total, Nat.min_eq_left hi]

/-- For fixed weight bound `K`, both the persistent table and the checking
table for any requested prefix fit in `(5 + 2*K) * (n + 1)` bits apiece. -/
theorem block_counting (n K : Nat) (a : Nat → Nat) (ha : ∀ i < n, a i ≤ K) :
    ∃ g < 2 ^ budget n K, Checks n K a g ∧
      ∀ i ≤ n, ∃ t < 2 ^ budget n K, LocalCheck n K a g (i / blockSize n) t ∧
        digit (width n K) t (i % blockSize n) = prefixSum a i := by
  have h := boundaries_check n K a ha
  exact ⟨boundaries n K a, h.lt, h, h.query⟩

/-! ## Signed weights for parsing prefix words -/

def signedPrefix (a : Nat → Int) : Nat → Int
  | 0 => 0
  | i + 1 => signedPrefix a i + a i

def shift (K : Nat) (a : Nat → Int) (i : Nat) : Nat := (a i + K).toNat

theorem shift_correct {n K : Nat} {a : Nat → Int} (ha : ∀ i < n, -(K : Int) ≤ a i)
    (i : Nat) (hi : i ≤ n) :
    (prefixSum (shift K a) i : Int) - (i : Int) * K = signedPrefix a i := by
  induction i with
  | zero => simp [prefixSum, signedPrefix]
  | succ i ih =>
    have hb : 0 ≤ a i + (K : Int) := by
      have := ha i hi
      omega
    have := ih (Nat.le_of_lt hi)
    rw [prefixSum, signedPrefix, Int.ofNat_add, shift, Int.toNat_of_nonneg hb,
      Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- A single table suffices also for weights in `[-K,K]`. Subtract the
known offset `i*K` from the queried digit to recover the signed total. -/
theorem signed_block_counting (n K : Nat) (a : Nat → Int)
    (ha : ∀ i < n, -(K : Int) ≤ a i ∧ a i ≤ (K : Int)) :
    ∃ g < 2 ^ budget n (2 * K), Checks n (2 * K) (shift K a) g ∧
      ∀ i ≤ n, ∃ t < 2 ^ budget n (2 * K),
        LocalCheck n (2 * K) (shift K a) g (i / blockSize n) t ∧
        (digit (width n (2 * K)) t (i % blockSize n) : Int) - (i : Int) * K =
          signedPrefix a i := by
  have hb : ∀ i < n, shift K a i ≤ 2 * K := by
    intro i hi
    have := (ha i hi).2
    unfold shift
    omega
  obtain ⟨g, hg, check, query⟩ := block_counting n (2 * K) (shift K a) hb
  refine ⟨g, hg, check, ?_⟩
  intro i hi
  obtain ⟨t, ht, loc, hval⟩ := query i hi
  refine ⟨t, ht, loc, ?_⟩
  rw [hval]
  exact shift_correct (fun j hj => (ha j hj).1) i hi

/-! ## From a linear bit budget to a polynomial numerical bound -/

/-- When `n` is a bit length for the input `p`, an output in `c*n` bits
is bounded by an explicit degree-`c` polynomial in `p`. -/
theorem polynomial_of_linear_bits {p q n c : Nat}
    (hp : 2 ^ n ≤ 2 * (p + 1)) (hq : q < 2 ^ (c * n)) :
    q < (2 * (p + 1)) ^ c := by
  rw [Nat.mul_comm c n, Nat.pow_mul] at hq
  exact Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_left hp c)

/-- Choosing the bit length as `blockSize p` handles `p = 0` as well. -/
theorem polynomial_of_affine_bits {p q c d : Nat}
    (hq : q < 2 ^ (c * blockSize p + d)) :
    q < (2 * (p + 1)) ^ c * 2 ^ d := by
  have hp : 2 ^ blockSize p ≤ 2 * (p + 1) := by
    rw [blockSize, Nat.pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.succ_ne_zero p))
  rw [Nat.pow_add, Nat.mul_comm c (blockSize p), Nat.pow_mul] at hq
  exact Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp c))

end SIT.Coding
