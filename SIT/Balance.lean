import SIT.Words
import SIT.Coding

/-!
# Prefix balances for the actual formula alphabet

A token contributes its arity minus one. A complete subtree has total
contribution `-1`, and every proper prefix of that subtree has nonnegative
contribution. The starting balance can be arbitrary, so the test works
inside a proof word, including after a line separator.
-/

namespace SIT.Balance

open Words

def arity : Tok → Nat
  | .v | .sep => 0
  | .tick | .zero | .neg => 1
  | .eq | .succ | .le | .imp | .iff | .all => 2
  | .add | .mul | .bd => 3

def delta (t : Tok) : Int := (arity t : Int) - 1

theorem delta_range (t : Tok) : -1 ≤ delta t ∧ delta t ≤ 2 := by
  cases t <;> decide

def balance : List Tok → Int
  | [] => 0
  | t :: ts => delta t + balance ts

theorem balance_append (s t : List Tok) : balance (s ++ t) = balance s + balance t := by
  induction s with
  | nil => simp [balance]
  | cons a s ih => simp only [List.cons_append, balance, ih, Int.add_assoc]

/-- A concatenation of `k` subtrees first reaches `-k` at its end. -/
structure Forest (w : List Tok) (k : Nat) : Prop where
  sum : balance w = -(k : Int)
  before : ∀ i < w.length, -(k : Int) < balance (w.take i)

abbrev Tree (w : List Tok) := Forest w 1

variable {s t w : List Tok} {k m : Nat}

private theorem forest_nil : Forest [] 0 := by
  exact ⟨by decide, by simp⟩

theorem Forest.append (hs : Forest s k) (ht : Forest t m) : Forest (s ++ t) (k + m) := by
  constructor
  · rw [balance_append, hs.sum, ht.sum]
    omega
  · intro i hi
    rw [List.length_append] at hi
    by_cases h : i < s.length
    · rw [List.take_append_of_le_length (Nat.le_of_lt h)]
      have := hs.before i h
      omega
    · have he : i = s.length + (i - s.length) := by omega
      rw [he, List.take_append, balance_append, hs.sum]
      have := ht.before (i - s.length) (by omega)
      omega

theorem node (r : Tok) (h : Forest w (arity r)) : Tree (r :: w) := by
  constructor
  · rw [balance, h.sum, delta]
    omega
  · intro i hi
    cases i with
    | zero => simp [balance]
    | succ i =>
      rw [List.take_succ_cons, balance, delta]
      have := h.before i (Nat.lt_of_succ_lt_succ hi)
      omega

theorem var_tree (x : Nat) : Tree (varWord x) := by
  induction x with
  | zero => exact node .v forest_nil
  | succ x ih => exact node .tick ih

theorem atom_tree (a : Atom) : Tree (atomWord a) := by
  cases a with
  | eq x y => exact node .eq ((var_tree x).append (var_tree y))
  | zero x => exact node .zero (var_tree x)
  | succ x y => exact node .succ ((var_tree x).append (var_tree y))
  | add x y z => exact node .add (((var_tree x).append (var_tree y)).append (var_tree z))
  | mul x y z => exact node .mul (((var_tree x).append (var_tree y)).append (var_tree z))
  | le x y => exact node .le ((var_tree x).append (var_tree y))

theorem word_tree (a : Fm) : Tree (word a) := by
  induction a with
  | atom c => exact atom_tree c
  | hole i => cases i
  | neg _ ha => exact node .neg ha
  | imp _ _ ha hb => exact node .imp (ha.append hb)
  | iff _ _ ha hb => exact node .iff (ha.append hb)
  | all x _ ha => exact node .all ((var_tree x).append ha)
  | bd x y _ ha => exact node .bd (((var_tree x).append (var_tree y)).append ha)

theorem Tree.whole (h : Tree w) : balance w = -1 := h.sum

theorem Tree.nonnegative (h : Tree w) (i : Nat) (hi : i < w.length) :
    0 ≤ balance (w.take i) := by
  have := h.before i hi
  omega

/-! ## Finding the end from a starting position -/

/-- Positions count consumed tokens. Thus `i` is the first token's index
and `j` is the exclusive end of the occurrence. -/
def FirstDrop (ts : List Tok) (i j : Nat) : Prop :=
  i < j ∧ j ≤ ts.length ∧
  balance (ts.take j) < balance (ts.take i) ∧
  ∀ k, i ≤ k → k < j → balance (ts.take i) ≤ balance (ts.take k)

theorem FirstDrop.unique {ts : List Tok} {i j j' : Nat}
    (h : FirstDrop ts i j) (h' : FirstDrop ts i j') : j = j' := by
  obtain ⟨hij, _, hdrop, hbefore⟩ := h
  obtain ⟨hij', _, hdrop', hbefore'⟩ := h'
  by_cases h : j < j'
  · have := hbefore' j (Nat.le_of_lt hij) h
    omega
  by_cases h' : j' < j
  · have := hbefore j' (Nat.le_of_lt hij') h'
    omega
  omega

theorem firstDrop (hw : Tree w) (u v : List Tok) :
    FirstDrop (u ++ w ++ v) u.length (u.length + w.length) := by
  have hpos : 0 < w.length := by
    cases w with
    | nil => have := hw.whole; simp [balance] at this
    | cons => simp
  rw [List.append_assoc]
  have hstart : balance ((u ++ (w ++ v)).take u.length) = balance u := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  unfold FirstDrop
  rw [hstart]
  refine ⟨by omega, by simp, ?_, ?_⟩
  · rw [List.take_append, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length, balance_append, hw.whole]
    omega
  · intro i hi hlo
    have he : i = u.length + (i - u.length) := by omega
    have hlt : i - u.length < w.length := by omega
    rw [he, List.take_append, List.take_append_of_le_length (Nat.le_of_lt hlt), balance_append]
    have := hw.nonnegative _ hlt
    omega

theorem firstDrop_iff (hw : Tree w) (u v : List Tok) (j : Nat) :
    FirstDrop (u ++ w ++ v) u.length j ↔ j = u.length + w.length := by
  exact ⟨fun h => h.unique (firstDrop hw u v), fun e => e.symm ▸ firstDrop hw u v⟩

/-! ## Short witnesses for the prefix comparisons -/

open Coding

def stream (ts : List Tok) (i : Nat) := delta (ts[i]?.getD .sep)

theorem stream_range (ts : List Tok) (i : Nat) :
    -2 ≤ stream ts i ∧ stream ts i ≤ 2 := by
  unfold stream
  have := delta_range (ts[i]?.getD .sep)
  omega

theorem stream_prefix (ts : List Tok) (i : Nat) (hi : i ≤ ts.length) :
    signedPrefix (stream ts) i = balance (ts.take i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [signedPrefix, ih (Nat.le_of_lt hi), List.take_succ_eq_append_getElem hi, balance_append,
      stream, List.getElem?_eq_getElem hi]
    simp [balance]

/-- At most thirteen bits per token plus a constant, for each witness separately. -/
def limit (ts : List Tok) := 2 ^ budget ts.length (2 * 2)

theorem limit_eq (ts : List Tok) : limit ts = 2 ^ (13 * (ts.length + 1)) := by
  exact congrArg (fun k : Nat => 2 ^ (k * (ts.length + 1))) (by decide : 5 + 2 * (2 * 2) = 13)

abbrev Table (ts : List Tok) (g : Nat) :=
  Checks ts.length (2 * 2) (shift 2 (stream ts)) g

abbrev AtBlock (ts : List Tok) (g i t : Nat) :=
  LocalCheck ts.length (2 * 2) (shift 2 (stream ts)) g (i / blockSize ts.length) t

def readBalance (ts : List Tok) (i t : Nat) : Int :=
  (Coding.digit (width ts.length (2 * 2)) t (i % blockSize ts.length) : Int) -
    (i : Int) * ((2 : Nat) : Int)

/-- A single persistent table suffices for every prefix. Each requested
prefix has its own, separately bounded, temporary witness. -/
theorem prefix_recovery (ts : List Tok) :
    ∃ g < limit ts, Table ts g ∧ ∀ i ≤ ts.length,
      ∃ t < limit ts, AtBlock ts g i t ∧ readBalance ts i t = balance (ts.take i) := by
  obtain ⟨g, hg, hc, query⟩ :=
    signed_block_counting ts.length 2 (stream ts) (fun i _ => stream_range ts i)
  refine ⟨g, hg, hc, ?_⟩
  intro i hi
  obtain ⟨t, ht, loc, key⟩ := query i hi
  exact ⟨t, ht, loc, key.trans (stream_prefix ts i hi)⟩

theorem Table.query_balance {ts : List Tok} {g : Nat} (hg : Table ts g)
    (i : Nat) (hi : i ≤ ts.length) :
    ∃ t < limit ts, AtBlock ts g i t ∧ readBalance ts i t = balance (ts.take i) := by
  obtain ⟨g', _, hg', query⟩ := prefix_recovery ts
  rw [hg.unique hg']
  exact query i hi

/-- Arbitrary accepted witnesses return the same value. -/
theorem Table.read_correct {ts : List Tok} {g i t : Nat}
    (hg : Table ts g) (hi : i ≤ ts.length) (ht : AtBlock ts g i t) :
    readBalance ts i t = balance (ts.take i) := by
  obtain ⟨t', _, ht', hv⟩ := hg.query_balance i hi
  have hj : i / blockSize ts.length < blocks ts.length := by
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le (blockSize_pos ts.length)).mpr
      (Nat.le_trans (Nat.div_mul_le_self i _) hi)
  rw [local_unique hg hg hj ht ht']
  exact hv

/-- Compare two prefix values through local certificates. -/
def Lower (ts : List Tok) (g i j : Nat) : Prop :=
  ∃ s < limit ts, AtBlock ts g i s ∧
    ∃ t < limit ts, AtBlock ts g j t ∧ readBalance ts j t < readBalance ts i s

theorem lower_iff {ts : List Tok} {g i j : Nat} (hg : Table ts g)
    (hi : i ≤ ts.length) (hj : j ≤ ts.length) :
    Lower ts g i j ↔ balance (ts.take j) < balance (ts.take i) := by
  constructor
  · rintro ⟨s, _, hs, t, _, ht, h⟩
    rwa [hg.read_correct hi hs, hg.read_correct hj ht] at h
  · intro h
    obtain ⟨s, hsb, hs, hvs⟩ := hg.query_balance i hi
    obtain ⟨t, htb, ht, hvt⟩ := hg.query_balance j hj
    exact ⟨s, hsb, hs, t, htb, ht, by rwa [hvs, hvt]⟩

def TableDrop (ts : List Tok) (g i j : Nat) : Prop :=
  i < j ∧ j ≤ ts.length ∧ Lower ts g i j ∧
  ∀ k, i ≤ k → k < j → ¬Lower ts g i k

theorem tableDrop_iff {ts : List Tok} {g i j : Nat} (hg : Table ts g) :
    TableDrop ts g i j ↔ FirstDrop ts i j := by
  constructor
  · rintro ⟨hij, hj, h, first⟩
    have hi : i ≤ ts.length := by omega
    refine ⟨hij, hj, (lower_iff hg hi hj).mp h, ?_⟩
    intro k hk hkj
    have hneg := first k hk hkj
    rw [lower_iff hg hi (by omega : k ≤ ts.length)] at hneg
    omega
  · rintro ⟨hij, hj, h, first⟩
    have hi : i ≤ ts.length := by omega
    refine ⟨hij, hj, (lower_iff hg hi hj).mpr h, ?_⟩
    intro k hk hkj
    rw [lower_iff hg hi (by omega : k ≤ ts.length)]
    have := first k hk hkj
    omega

/-- A single table identifies the exclusive end of every variable or
formula occurrence, with no separate table of starting and ending positions. -/
theorem all_endpoints (ts : List Tok) :
    ∃ g < limit ts, Table ts g ∧
      ∀ u w v, ts = u ++ w ++ v → Tree w →
        ∀ j, TableDrop ts g u.length j ↔ j = u.length + w.length := by
  obtain ⟨g, hsize, hg, _⟩ := prefix_recovery ts
  refine ⟨g, hsize, hg, ?_⟩
  intro u w v he hw j
  rw [tableDrop_iff hg, he]
  exact firstDrop_iff hw u v j

end SIT.Balance
