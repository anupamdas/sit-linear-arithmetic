import SIT.Syntax

/-!
# Prefix notation for formulas and sequences of proof lines

All terms are variables. Index `x` is represented by `x` ticks and a
terminator. Each formula constructor has a distinct tag of fixed arity.
A line carries its entire formula followed by a separator.
-/

namespace SIT.Words

inductive Tok where
  | tick | v | eq | zero | succ | add | mul | le
  | imp | neg | iff | all | bd | sep
  deriving DecidableEq, Repr

def digit : Tok → Nat
  | .tick => 0
  | .v => 1
  | .eq => 2
  | .zero => 3
  | .succ => 4
  | .add => 5
  | .mul => 6
  | .le => 7
  | .imp => 8
  | .neg => 9
  | .iff => 10
  | .all => 11
  | .bd => 12
  | .sep => 13

theorem digit_lt (t : Tok) : digit t < 14 := by cases t <;> decide

theorem digit_inj {s t : Tok} (h : digit s = digit t) : s = t := by
  cases s <;> cases t <;> simp [digit] at h ⊢

def varWord : Nat → List Tok
  | 0 => [.v]
  | x + 1 => .tick :: varWord x

def atomWord : Atom → List Tok
  | .eq x y => .eq :: (varWord x ++ varWord y)
  | .zero x => .zero :: varWord x
  | .succ x y => .succ :: (varWord x ++ varWord y)
  | .add x y z => .add :: (varWord x ++ varWord y ++ varWord z)
  | .mul x y z => .mul :: (varWord x ++ varWord y ++ varWord z)
  | .le x y => .le :: (varWord x ++ varWord y)

def word : Fm → List Tok
  | .atom a => atomWord a
  | .hole i _ => nomatch i
  | .imp a b => .imp :: (word a ++ word b)
  | .neg a => .neg :: word a
  | .iff a b => .iff :: (word a ++ word b)
  | .all x a => .all :: (varWord x ++ word a)
  | .bd x y a => .bd :: (varWord x ++ varWord y ++ word a)

def proofWord : List Fm → List Tok
  | [] => []
  | a :: p => word a ++ .sep :: proofWord p

/-! ## Exact lengths -/

@[simp] theorem varWord_length (x : Nat) : (varWord x).length = varLen x := by
  induction x <;> simp_all [varWord, varLen]

@[simp] theorem atomWord_length (a : Atom) : (atomWord a).length = a.len := by
  cases a <;> simp [atomWord, Atom.len, Atom.vars] <;> omega

@[simp] theorem word_length (a : Fm) : (word a).length = a.len := by
  induction a with
  | hole i => cases i
  | _ => simp_all [word, Form.len] <;> omega

@[simp] theorem proofWord_length (p : List Fm) :
    (proofWord p).length = (p.map Form.len).sum + p.length := by
  induction p <;> simp_all [proofWord] <;> omega

theorem proofWord_weight (p : List Fm) :
    (proofWord p).length = (p.map (fun a => a.len + 1)).sum := by
  induction p <;> simp_all [proofWord] <;> omega

theorem proofWord_append (p q : List Fm) :
    proofWord (p ++ q) = proofWord p ++ proofWord q := by
  induction p <;> simp_all [proofWord, List.append_assoc]

/-! ## Unique decomposition of prefixes -/

@[simp] theorem var_prefix (x y : Nat) (u v : List Tok) :
    varWord x ++ u = varWord y ++ v ↔ x = y ∧ u = v := by
  induction x generalizing y with
  | zero => cases y <;> simp [varWord]
  | succ x ih => cases y <;> simp [varWord, ih]

@[simp] theorem atom_prefix (a b : Atom) (u v : List Tok) :
    atomWord a ++ u = atomWord b ++ v ↔ a = b ∧ u = v := by
  cases a <;> cases b <;> simp [atomWord, List.append_assoc, and_assoc]

theorem word_prefix (a b : Fm) (u v : List Tok) :
    word a ++ u = word b ++ v ↔ a = b ∧ u = v := by
  induction a generalizing b u v with
  | hole i => cases i
  | atom c =>
    cases b with
    | hole i => cases i
    | atom d => simp [word]
    | _ => cases c <;> simp [word, atomWord, List.append_assoc]
  | imp a₁ a₂ ih₁ ih₂ | iff a₁ a₂ ih₁ ih₂ =>
    cases b with
    | hole i => cases i
    | atom d => cases d <;> simp [word, atomWord, List.append_assoc]
    | _ => simp [word, List.append_assoc, ih₁, ih₂, and_assoc]
  | neg a ih | all _ a ih | bd _ _ a ih =>
    cases b with
    | hole i => cases i
    | atom d => cases d <;> simp [word, atomWord, List.append_assoc]
    | _ => simp [word, List.append_assoc, ih, and_assoc]

theorem word_inj {a b : Fm} (h : word a = word b) : a = b :=
  ((word_prefix a b [] []).mp (by simpa using h)).1

theorem proofWord_inj {p q : List Fm} (h : proofWord p = proofWord q) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [proofWord]
  | cons a p ih =>
    cases q with
    | nil => simp [proofWord] at h
    | cons b q =>
      have hh := (word_prefix a b _ _).mp h
      have he := List.cons.inj hh.2
      rw [hh.1, ih he.2]

/-! ## Numerical representation

The first token occupies the least significant four bits. One sentinel
bit immediately above the last token preserves any high zero digits.
-/

def pack : List Tok → Nat
  | [] => 1
  | t :: ts => digit t + 16 * pack ts

theorem pack_pos (ts : List Tok) : 0 < pack ts := by
  induction ts <;> simp only [pack] <;> omega

theorem pack_inj {s t : List Tok} (h : pack s = pack t) : s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons y ys => have := pack_pos ys; simp only [pack] at h; omega
  | cons x xs ih =>
    cases t with
    | nil => have := pack_pos xs; simp only [pack] at h; omega
    | cons y ys =>
      have := digit_lt x
      have := digit_lt y
      simp only [pack] at h
      have hxy : digit x = digit y := by omega
      have htail : pack xs = pack ys := by omega
      rw [digit_inj hxy, ih htail]

theorem pack_bounds (ts : List Tok) :
    2 ^ (4 * ts.length) ≤ pack ts ∧ pack ts < 2 ^ (4 * ts.length + 1) := by
  rw [Nat.pow_succ, Nat.pow_mul]
  change 16 ^ ts.length ≤ pack ts ∧ pack ts < 16 ^ ts.length * 2
  induction ts with
  | nil => decide
  | cons x xs ih =>
    have := digit_lt x
    rw [List.length_cons, Nat.pow_succ, pack]
    omega

/-- A token is recovered by division and a remainder. -/
theorem pack_digit (ts : List Tok) (i : Nat) (hi : i < ts.length) :
    pack ts / 16 ^ i % 16 = digit ts[i] := by
  induction ts generalizing i with
  | nil => simp at hi
  | cons t ts ih =>
    have ht : digit t < 16 := Nat.lt_trans (digit_lt t) (by decide)
    cases i with
    | zero =>
      simp [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    | succ i =>
      rw [pack, Nat.pow_succ, Nat.mul_comm (16 ^ i), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ht, Nat.zero_add]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- Concatenation in base 16, with one overlapping sentinel bit removed. -/
theorem pack_append (s t : List Tok) :
    pack (s ++ t) + 16 ^ s.length = pack s + 16 ^ s.length * pack t := by
  induction s with
  | nil => simp [pack, Nat.add_comm]
  | cons x xs ih =>
    rw [List.cons_append, pack, pack, List.length_cons, Nat.pow_succ,
      Nat.mul_comm (16 ^ xs.length), Nat.mul_assoc]
    omega

theorem pack_log2 (ts : List Tok) : (pack ts).log2 = 4 * ts.length := by
  have h := Nat.ne_of_gt (pack_pos ts)
  have hb := pack_bounds ts
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt h).mpr hb.2))
    ((Nat.le_log2 h).mpr hb.1)

def code (a : Fm) := pack (word a)
def proofCode (p : List Fm) := pack (proofWord p)

theorem code_inj {a b : Fm} (h : code a = code b) : a = b :=
  word_inj (pack_inj h)

theorem proofCode_inj {p q : List Fm} (h : proofCode p = proofCode q) : p = q :=
  proofWord_inj (pack_inj h)

theorem code_bounds (a : Fm) :
    2 ^ (4 * a.len) ≤ code a ∧ code a < 2 ^ (4 * a.len + 1) := by
  simpa only [code, word_length] using pack_bounds (word a)

theorem proofCode_bounds (p : List Fm) :
    let n := 4 * ((p.map Form.len).sum + p.length)
    2 ^ n ≤ proofCode p ∧ proofCode p < 2 ^ (n + 1) := by
  simpa only [proofCode, proofWord_length] using pack_bounds (proofWord p)

theorem code_log2 (a : Fm) : (code a).log2 = 4 * a.len := by
  rw [code, pack_log2, word_length]

theorem proofCode_log2 (p : List Fm) :
    (proofCode p).log2 = 4 * (p.map (fun a => a.len + 1)).sum := by
  rw [proofCode, pack_log2, proofWord_weight]

end SIT.Words
