import Blocks.Capacity

/-!
# A tape of disjoint binary fields

A repeated reference can specify the same field many times. Conflicting
specifications are excluded by a local condition. The packed natural
number has no other nonzero bits.
-/
namespace Blocks.Tape

def read (t i w : Nat) := (t >>> i) % 2^w
def flip (t i : Nat) := t.testBit i ≠ t.testBit (i+1)

variable {t i j k n w d : Nat}

theorem bit_read (t i : Nat) (h : j < w) :
    (read t i w).testBit j = t.testBit (i+j) := by
  simp only [read,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,
    Nat.testBit_shiftRight]

theorem read_lt (t i w : Nat) : read t i w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem bit_zero (n : Nat) : Nat.testBit 0 n = false :=
  Nat.testBit_lt_two_pow (Nat.two_pow_pos _)

theorem high_zero (h : n < 2^i) (k : i ≤ j) : n.testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) k))

theorem visible (h : read t i (w+1) = n) (lo : 0 < n) (hi : n < 2^w) :
    ∃ j < w, flip t (i+j) := by
  apply Classical.byContradiction
  intro hn
  have one : ∀ j, j ≤ w → n.testBit j = n.testBit 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      rw [← ih (by omega),← h,bit_read _ _ (by omega : j+1 < w+1),
        bit_read _ _ (by omega : j < w+1),← Nat.add_assoc]
      exact Eq.symm (Classical.byContradiction fun g => hn ⟨j,hj,g⟩)
  have e : n = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [bit_zero]
    by_cases hj : j ≤ w
    · rw [one _ hj,← one _ (Nat.le_refl w)]
      exact Nat.testBit_lt_two_pow hi
    · exact high_zero hi (by omega)
  omega

/-- A concrete left-to-right tabulation, little endian. -/
def write : Nat → (Nat → Bool) → Nat
  | 0,_ => 0
  | n+1,f => (if f 0 then 1 else 0) + 2*write n (fun i => f (i+1))

theorem write_lt (n : Nat) (f : Nat → Bool) : write n f < 2^n := by
  induction n generalizing f with
  | zero => simp [write]
  | succ n ih =>
    rw [write,Nat.pow_succ']
    have := ih (fun i => f (i+1))
    split <;> omega

theorem bit_write (f : Nat → Bool) (h : i < n) : (write n f).testBit i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [write]
    have small : (if f 0 then 1 else 0) < (2 : Nat) := by split <;> decide
    cases i with
    | zero =>
      rw [Nat.testBit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
      cases e : f 0 <;> simp
    | succ i =>
      rw [Nat.testBit_succ,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt small,Nat.zero_add]
      exact ih (fun j => f (j+1)) (Nat.lt_of_succ_lt_succ h)

structure Cell where
  pos : Nat
  size : Nat
  value : Nat
  deriving DecidableEq

def Cell.fit (c : Cell) (n : Nat) := c.pos + c.size ≤ n ∧ c.value < 2^c.size

def Separated (a b : Cell) :=
  a = b ∨ a.pos + a.size ≤ b.pos ∨ b.pos + b.size ≤ a.pos

def Cell.on (c : Cell) (j : Nat) :=
  decide (c.pos ≤ j ∧ j < c.pos+c.size) && c.value.testBit (j-c.pos)

def bit (l : List Cell) (j : Nat) := l.any (fun c => c.on j)
def pack (n : Nat) (l : List Cell) := write n (bit l)

structure Good (n : Nat) (l : List Cell) : Prop where
  fits : ∀ c ∈ l, c.fit n
  sep : ∀ a ∈ l, ∀ b ∈ l, Separated a b

variable {l : List Cell} {a b : Cell}

theorem pack_lt (n : Nat) (l : List Cell) : pack n l < 2^n := write_lt _ _

theorem bit_spec (h : Good n l) (ha : a ∈ l) (hj : j < a.size) :
    bit l (a.pos+j) = a.value.testBit j := by
  have e : a.on (a.pos+j) = a.value.testBit j := by
    simp [Cell.on,hj,Nat.add_sub_cancel_left]
  apply Bool.eq_iff_iff.mpr
  rw [bit,List.any_eq_true]
  constructor
  · rintro ⟨b,hb,hb'⟩
    rcases h.sep a ha b hb with rfl|h'|h'
    · rwa [← e]
    · simp only [Cell.on,Bool.and_eq_true,decide_eq_true_eq] at hb'
      omega
    · simp only [Cell.on,Bool.and_eq_true,decide_eq_true_eq] at hb'
      omega
  · exact fun g => ⟨a,ha,e.trans g⟩

theorem read_pack (h : Good n l) (ha : a ∈ l) :
    read (pack n l) a.pos a.size = a.value := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hf := h.fits _ ha
  by_cases e : j < a.size
  · rw [bit_read _ _ e,pack,bit_write _ (by have := hf.1; omega),bit_spec h ha e]
  · rw [high_zero (read_lt _ _ _) (Nat.le_of_not_gt e),
      high_zero hf.2 (Nat.le_of_not_gt e)]

theorem source (h : (pack n l).testBit i = true) :
    ∃ c ∈ l, c.pos ≤ i ∧ i < c.pos+c.size := by
  have hi : i < n := by
    apply Nat.lt_of_not_ge
    intro he
    rw [high_zero (pack_lt _ _) he] at h
    contradiction
  rw [pack,bit_write _ hi,bit,List.any_eq_true] at h
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,of_decide_eq_true (Bool.and_eq_true_iff.mp he).1⟩

end Blocks.Tape

