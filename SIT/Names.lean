import Std

/-!
# Binary descriptions of unary variable names

A variable of index `i` is still written with `i` ticks and a final variable
token.  The *description* used by a proof of well-formedness or distinctness
can instead apply the two fixed operations `D₀`, `D₁`.  Each operation occurs
once in the description even though evaluating it doubles a string.

The certificates below contain every intermediate description in full.
The cost is the length of an explicit flat token list, with no sharing.
This is a combinatorial statement about a grammar and its certificates.
-/

namespace SIT.Names

inductive Letter where
  | tick
  | var
  deriving DecidableEq, Repr

def word (n : Nat) : List Letter :=
  List.replicate n .tick ++ [.var]

@[simp] theorem word_length (n : Nat) : (word n).length = n + 1 := by
  simp [word]

theorem word_injective {i j : Nat} (h : word i = word j) : i = j := by
  have := congrArg List.length h
  simpa using this

/-- Remove the terminator, concatenate the prefix with itself, optionally
append one more tick, and restore the terminator. -/
def doubleWord (b : Bool) (w : List Letter) : List Letter :=
  ((w.dropLast ++ w.dropLast) ++ List.replicate b.toNat .tick) ++ [.var]

@[simp] theorem doubleWord_word (b : Bool) (i : Nat) :
    doubleWord b (word i) = word (2 * i + b.toNat) := by
  simp [doubleWord, word, Nat.two_mul]

inductive Graph where
  | zero
  | digit (b : Bool) (sub : Graph)
  deriving DecidableEq, Repr

def Graph.index : Graph → Nat
  | .zero => 0
  | .digit b g => 2 * g.index + b.toNat

def Graph.eval : Graph → List Letter
  | .zero => word 0
  | .digit b g => doubleWord b g.eval

@[simp] theorem Graph.eval_eq (g : Graph) : g.eval = word g.index := by
  induction g with
  | zero => rfl
  | digit b g ih => simp [Graph.eval, Graph.index, ih]

def low (n : Nat) : Bool := decide (n % 2 = 1)

theorem low_value (n : Nat) : (low n).toNat = n % 2 := by
  by_cases h : n % 2 = 1
  · simp [low, h]
  · have h0 : n % 2 = 0 := by omega
    simp [low, h0]

def encode (n : Nat) : Graph :=
  if n = 0 then .zero else .digit (low n) (encode (n / 2))
termination_by n
decreasing_by omega

@[simp] theorem encode_zero : encode 0 = .zero := by
  rw [encode, if_pos rfl]

@[simp] theorem index_encode (n : Nat) : (encode n).index = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      simp [Graph.index]
    · rw [encode, if_neg h, Graph.index, ih (n / 2) (by omega), low_value]
      omega

@[simp] theorem eval_encode (n : Nat) : (encode n).eval = word n := by
  simp

inductive Token where
  | base
  | step (b : Bool)
  | name
  | different
  deriving DecidableEq, Repr

def Graph.flat : Graph → List Token
  | .zero => [.base]
  | .digit b g => .step b :: g.flat

/-- The recursive description is logarithmic in the index. -/
theorem flat_length_of_lt {n h : Nat} (hn : n < 2 ^ h) :
    (encode n).flat.length ≤ h + 1 := by
  induction h generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    simp [Graph.flat]
  | succ h ih =>
    by_cases hz : n = 0
    · subst n
      simp [Graph.flat]
    · rw [Nat.pow_succ] at hn
      have ht := ih (n := n / 2) (by omega)
      rw [encode, if_neg hz, Graph.flat, List.length_cons]
      omega

theorem flat_length (n : Nat) : (encode n).flat.length ≤ n.log2 + 2 :=
  flat_length_of_lt Nat.lt_log2_self

/-- Name verification starts with the base rule and applies a digit rule
at each successive stage. Lists are stored with the conclusion first. -/
inductive Verifies : Graph → List Graph → Prop
  | base : Verifies .zero [.zero]
  | step {g : Graph} {l : List Graph} (b : Bool) :
      Verifies g l → Verifies (.digit b g) (.digit b g :: l)

def Graph.trace : Graph → List Graph
  | .zero => [.zero]
  | .digit b g => .digit b g :: g.trace

theorem Graph.trace_valid (g : Graph) : Verifies g g.trace := by
  induction g with
  | zero => exact .base
  | digit b g ih => exact .step b ih

def printNames (l : List Graph) : List Token :=
  l.flatMap fun g => .name :: g.flat

theorem name_length_of_lt {n h : Nat} (hn : n < 2 ^ h) :
    (printNames (encode n).trace).length ≤ (h + 1) * (h + 2) := by
  induction h generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    simp [Graph.trace, printNames, Graph.flat]
  | succ h ih =>
    by_cases hz : n = 0
    · subst n
      simp only [encode_zero, Graph.trace, printNames, Graph.flat,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
        List.length_nil]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    · rw [Nat.pow_succ] at hn
      have ht : n / 2 < 2 ^ h := by omega
      have hi := ih ht
      have hs := flat_length_of_lt ht
      rw [encode, if_neg hz, Graph.trace]
      simp only [printNames, List.flatMap_cons, List.length_append, List.length_cons,
        Graph.flat, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hi ⊢
      omega

/-- Zero is treated as having an unlimited supply of leading zero bits. -/
def Graph.bit : Graph → Bool
  | .zero => false
  | .digit b _ => b

def Graph.half : Graph → Graph
  | .zero => .zero
  | .digit _ g => g

theorem Graph.bit_index (g : Graph) : g.bit = low g.index := by
  cases g with
  | zero => rfl
  | digit b g =>
    cases b <;> simp [Graph.bit, low, Graph.index] <;> omega

theorem Graph.half_index (g : Graph) : g.half.index = g.index / 2 := by
  cases g with
  | zero => rfl
  | digit b g =>
    cases b <;> simp [Graph.half, Graph.index] <;> omega

@[simp] theorem bit_encode (n : Nat) : (encode n).bit = low n := by
  rw [Graph.bit_index, index_encode]

@[simp] theorem half_encode (n : Nat) : (encode n).half = encode (n / 2) := by
  by_cases hz : n = 0
  · subst n
    simp [Graph.half]
  · rw [encode, if_neg hz, Graph.half]

/-- Opposite low bits separate the two names immediately. Equal low
bits reduce the problem to the two half indices. -/
inductive Separates : Graph → Graph → List (Graph × Graph) → Prop
  | stop {g f : Graph} (h : g.bit ≠ f.bit) : Separates g f [(g,f)]
  | step {g f : Graph} {l : List (Graph × Graph)}
      (h : g.bit = f.bit) (sub : Separates g.half f.half l) :
      Separates g f ((g,f) :: l)

theorem Separates.sound {g f : Graph} {l : List (Graph × Graph)}
    (d : Separates g f l) : g.eval ≠ f.eval := by
  induction d with
  | @stop g f h =>
    intro he
    simp only [Graph.eval_eq] at he
    exact h (by rw [Graph.bit_index, Graph.bit_index, word_injective he])
  | @step g f l _ _ ih =>
    intro he
    simp only [Graph.eval_eq] at he
    apply ih
    rw [Graph.eval_eq, Graph.eval_eq, Graph.half_index, Graph.half_index,
      word_injective he]

def comparison : Nat → Nat → Nat → List (Graph × Graph)
  | 0, _, _ => []
  | h + 1, n, m =>
    if low n = low m then
      (encode n, encode m) :: comparison h (n / 2) (m / 2)
    else [(encode n, encode m)]

theorem comparison_valid {h n m : Nat} (hn : n < 2 ^ h) (hm : m < 2 ^ h)
    (hne : n ≠ m) : Separates (encode n) (encode m) (comparison h n m) := by
  induction h generalizing n m with
  | zero => simp at hn hm; omega
  | succ h ih =>
    rw [Nat.pow_succ] at hn hm
    rw [comparison]
    split
    · next hb =>
      apply Separates.step (by simpa using hb)
      rw [half_encode, half_encode]
      have hb' := congrArg Bool.toNat hb
      simp only [low_value] at hb'
      apply ih <;> omega
    · next hb => exact .stop (by simpa using hb)

def printPairs (l : List (Graph × Graph)) : List Token :=
  l.flatMap fun p => .different :: (p.1.flat ++ p.2.flat)

theorem pair_length_of_lt {h n m : Nat} (hn : n < 2 ^ h) (hm : m < 2 ^ h) :
    (printPairs (comparison h n m)).length ≤ h * (h + 1) + h * (h + 2) := by
  induction h generalizing n m with
  | zero => simp [comparison, printPairs]
  | succ h ih =>
    have hs := flat_length_of_lt hn
    have ht := flat_length_of_lt hm
    rw [Nat.pow_succ] at hn hm
    have hi := ih (n := n / 2) (m := m / 2) (by omega) (by omega)
    rw [comparison]
    split <;>
      simp only [printPairs, List.flatMap_cons, List.flatMap_nil,
        List.length_append, List.length_nil, List.length_cons, Nat.add_mul,
        Nat.mul_add, Nat.one_mul, Nat.mul_one] at hi ⊢ <;> omega

/-- The two name proofs and the distinctness proof, serialized together. -/
def certificate (h n m : Nat) : List Token :=
  printNames (encode n).trace ++ printNames (encode m).trace ++
    printPairs (comparison h n m)

theorem certificate_quadratic {h n m : Nat} (hn : n < 2 ^ h) (hm : m < 2 ^ h) :
    (certificate h n m).length ≤ 4 * ((h + 2) * (h + 2)) := by
  have h₁ := name_length_of_lt hn
  have h₂ := name_length_of_lt hm
  have h₃ := pair_length_of_lt hn hm
  simp only [certificate, List.length_append, Nat.add_mul, Nat.mul_add,
    Nat.one_mul, Nat.mul_one] at h₁ h₂ h₃ ⊢
  omega

theorem square_le_exp (h : Nat) : (h + 2) * (h + 2) ≤ 9 * 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases h0 : h = 0
    · subst h; decide
    · rw [Nat.pow_succ]
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
      omega

def depth (n m : Nat) : Nat := (max n m).log2 + 1

theorem depth_bounds (n m : Nat) : n < 2 ^ depth n m ∧ m < 2 ^ depth n m := by
  have h : max n m < 2 ^ depth n m := Nat.lt_log2_self
  omega

theorem certificate_linear (n m : Nat) :
    (certificate (depth n m) n m).length ≤ 72 * (max n m + 1) := by
  obtain ⟨hn, hm⟩ := depth_bounds n m
  have h₁ := certificate_quadratic hn hm
  have h₂ := square_le_exp (depth n m)
  have h₃ : 2 ^ (max n m).log2 ≤ max n m + 1 := by
    by_cases h : max n m = 0
    · simp [h]
    · exact Nat.le_succ_of_le (Nat.log2_self_le h)
  unfold depth at h₂ h₁ ⊢
  rw [Nat.pow_succ] at h₂
  omega

/-- Explicit certificates for two different unary variables, with cost
bounded by a constant times the length of the larger input word. -/
theorem distinct_names {n m : Nat} (hne : n ≠ m) :
    Verifies (encode n) (encode n).trace ∧
    Verifies (encode m) (encode m).trace ∧
    Separates (encode n) (encode m) (comparison (depth n m) n m) ∧
    (certificate (depth n m) n m).length ≤ 72 * (word (max n m)).length := by
  obtain ⟨hn, hm⟩ := depth_bounds n m
  exact ⟨Graph.trace_valid _, Graph.trace_valid _, comparison_valid hn hm hne,
    by simpa using certificate_linear n m⟩

theorem name_linear (n : Nat) :
    (printNames (encode n).trace).length ≤ 18 * (word n).length := by
  have h₁ := name_length_of_lt (n := n) Nat.lt_log2_self
  have h₂ := square_le_exp (n.log2 + 1)
  have h₃ : 2 ^ n.log2 ≤ n + 1 := by
    by_cases h : n = 0
    · simp [h]
    · exact Nat.le_succ_of_le (Nat.log2_self_le h)
  rw [Nat.pow_succ] at h₂
  rw [word_length]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h₁ h₂
  omega

/-! ## Decoding the serialized traces -/

def readGraph : List Token → Option (Graph × List Token)
  | .base :: t => some (.zero, t)
  | .step b :: t => do
      let (g,r) ← readGraph t
      return (.digit b g,r)
  | _ => none

@[simp] theorem readGraph_flat (g : Graph) (t : List Token) :
    readGraph (g.flat ++ t) = some (g,t) := by
  induction g with
  | zero => rfl
  | digit b g ih => simp [Graph.flat, readGraph, ih]

inductive Line where
  | name (g : Graph)
  | different (g f : Graph)
  deriving DecidableEq, Repr

def Line.flat : Line → List Token
  | .name g => .name :: g.flat
  | .different g f => .different :: (g.flat ++ f.flat)

def readLine : List Token → Option (Line × List Token)
  | .name :: t => do
      let (g,r) ← readGraph t
      return (.name g,r)
  | .different :: t => do
      let (g,r) ← readGraph t
      let (f,s) ← readGraph r
      return (.different g f,s)
  | _ => none

@[simp] theorem readLine_flat (l : Line) (t : List Token) :
    readLine (l.flat ++ t) = some (l,t) := by
  cases l <;> simp [Line.flat, readLine, List.append_assoc]

def readLines : Nat → List Token → Option (List Line)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, a :: t => do
      let (l,r) ← readLine (a :: t)
      let ls ← readLines k r
      return l :: ls

theorem readLines_flat (ls : List Line) (k : Nat)
    (hk : (ls.flatMap Line.flat).length ≤ k) :
    readLines k (ls.flatMap Line.flat) = some ls := by
  induction ls generalizing k with
  | nil => cases k <;> rfl
  | cons l ls ih =>
    have hp : 0 < l.flat.length := by cases l <;> simp [Line.flat]
    rw [List.flatMap_cons, List.length_append] at hk
    rw [List.flatMap_cons]
    cases k with
    | zero => omega
    | succ k =>
      have ht := ih k (by omega)
      have hr := readLine_flat l (ls.flatMap Line.flat)
      cases he : l.flat with
      | nil => simp [he] at hp
      | cons a t =>
        rw [he, List.cons_append] at hr
        simp [readLines, hr, ht]

theorem read_certificate (h n m : Nat) :
    readLines (certificate h n m).length (certificate h n m) =
      some ((encode n).trace.map Line.name ++ (encode m).trace.map Line.name ++
        (comparison h n m).map (fun p => Line.different p.1 p.2)) := by
  let ls := (encode n).trace.map Line.name ++ (encode m).trace.map Line.name ++
    (comparison h n m).map (fun p => Line.different p.1 p.2)
  have hf : certificate h n m = ls.flatMap Line.flat := by
    simp [ls, certificate, printNames, printPairs, List.flatMap_map,
      Function.comp_def, Line.flat]
  rw [hf]
  exact readLines_flat ls _ (Nat.le_refl _)

/-- Replacing tokens by any fixed fragments preserves a linear cost bound. -/
theorem expanded_certificate_linear {α : Type} (emit : Token → List α) (K : Nat)
    (bound : ∀ t, (emit t).length ≤ K) (n m : Nat) :
    ((certificate (depth n m) n m).flatMap emit).length ≤
      K * (72 * (max n m + 1)) := by
  have aux (l : List Token) : (l.flatMap emit).length ≤ K * l.length := by
    induction l with
    | nil => simp
    | cons t l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      have := bound t
      omega
  exact Nat.le_trans (aux _) (Nat.mul_le_mul_left K (certificate_linear n m))

end SIT.Names
