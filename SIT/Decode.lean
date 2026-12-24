import SIT.Words

/-!
# Executable decoders for prefix words and proof lists

One four-bit digit is read at each unpacking step. The formula parser
returns the remaining suffix, so two consecutive children can be read
without guessing where to split the word. Recursion fuel is bounded by
the token count. The public decoders check the candidate by re-encoding.
-/

namespace SIT.Decode

open Words

def token : Nat → Option Tok
  | 0 => some .tick
  | 1 => some .v
  | 2 => some .eq
  | 3 => some .zero
  | 4 => some .succ
  | 5 => some .add
  | 6 => some .mul
  | 7 => some .le
  | 8 => some .imp
  | 9 => some .neg
  | 10 => some .iff
  | 11 => some .all
  | 12 => some .bd
  | 13 => some .sep
  | _ => none

@[simp] theorem token_digit (t : Tok) : token (digit t) = some t := by
  cases t <;> rfl

def readDigits : Nat → Nat → Option (List Tok)
  | 0, n => if n = 1 then some [] else none
  | k + 1, n => do
    let t ← token (n % 16)
    let ts ← readDigits k (n / 16)
    return t :: ts

theorem readDigits_pack (ts : List Tok) :
    readDigits ts.length (pack ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht : digit t < 16 := Nat.lt_trans (digit_lt t) (by decide)
    rw [List.length_cons, readDigits, pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht,
      token_digit, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ht, Nat.zero_add, ih]
    rfl

def unpack (n : Nat) := readDigits (n.log2 / 4) n

@[simp] theorem unpack_pack (ts : List Tok) : unpack (pack ts) = some ts := by
  rw [unpack, pack_log2, Nat.mul_div_cancel_left _ (by decide), readDigits_pack]

def readVar : List Tok → Option (Nat × List Tok)
  | .v :: ts => some (0, ts)
  | .tick :: ts => do
    let (x, rest) ← readVar ts
    return (x + 1, rest)
  | _ => none

@[simp] theorem readVar_word (x : Nat) (ts : List Tok) :
    readVar (varWord x ++ ts) = some (x, ts) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [varWord, List.cons_append, readVar, ih]
    rfl

def readAtom : List Tok → Option (Atom × List Tok)
  | .zero :: ts => do
    let (x, u) ← readVar ts
    return (.zero x, u)
  | .eq :: ts => do
    let (x, u) ← readVar ts
    let (y, v) ← readVar u
    return (.eq x y, v)
  | .succ :: ts => do
    let (x, u) ← readVar ts
    let (y, v) ← readVar u
    return (.succ x y, v)
  | .le :: ts => do
    let (x, u) ← readVar ts
    let (y, v) ← readVar u
    return (.le x y, v)
  | .add :: ts => do
    let (x, u) ← readVar ts
    let (y, v) ← readVar u
    let (z, w) ← readVar v
    return (.add x y z, w)
  | .mul :: ts => do
    let (x, u) ← readVar ts
    let (y, v) ← readVar u
    let (z, w) ← readVar v
    return (.mul x y z, w)
  | _ => none

@[simp] theorem readAtom_word (a : Atom) (ts : List Tok) :
    readAtom (atomWord a ++ ts) = some (a, ts) := by
  cases a <;> simp [atomWord, List.append_assoc, readAtom]

def readFormula : Nat → List Tok → Option (Fm × List Tok)
  | 0, _ => none
  | k + 1, .imp :: ts => do
    let (a, u) ← readFormula k ts
    let (b, v) ← readFormula k u
    return (.imp a b, v)
  | k + 1, .iff :: ts => do
    let (a, u) ← readFormula k ts
    let (b, v) ← readFormula k u
    return (.iff a b, v)
  | k + 1, .neg :: ts => do
    let (a, u) ← readFormula k ts
    return (.neg a, u)
  | k + 1, .all :: ts => do
    let (x, u) ← readVar ts
    let (a, v) ← readFormula k u
    return (.all x a, v)
  | k + 1, .bd :: ts => do
    let (x, u) ← readVar ts
    let (y, v) ← readVar u
    let (a, w) ← readFormula k v
    return (.bd x y a, w)
  | _ + 1, ts => do
    let (a, u) ← readAtom ts
    return (.atom a, u)

theorem readFormula_atom (a : Atom) (ts : List Tok) (k : Nat) :
    readFormula (k + 1) (atomWord a ++ ts) = some (.atom a, ts) := by
  have h := readAtom_word a ts
  cases a <;> simp only [atomWord, List.cons_append, readFormula] at * <;> rw [h] <;> rfl

theorem readFormula_word (a : Fm) (ts : List Tok) (k : Nat) (hk : a.len ≤ k) :
    readFormula k (word a ++ ts) = some (a, ts) := by
  induction a generalizing ts k with
  | hole i => cases i
  | atom a =>
    cases k with
    | zero => simp [Form.len, Atom.len] at hk
    | succ k => exact readFormula_atom a ts k
  | neg a ih | all _ a ih | bd _ _ a ih =>
    simp only [Form.len] at hk
    cases k with
    | zero => omega
    | succ k =>
      have hh := ih ts k (by omega)
      simp [word, List.append_assoc, readFormula, hh]
  | imp a b iha ihb | iff a b iha ihb =>
    simp only [Form.len] at hk
    cases k with
    | zero => omega
    | succ k =>
      have ha := iha (word b ++ ts) k (by omega)
      have hb := ihb ts k (by omega)
      simp [word, List.append_assoc, readFormula, ha, hb]

/-- Every line must end with a separator, including the final line. -/
def readProof : Nat → List Tok → Option (List Fm)
  | 0, ts => if ts = [] then some [] else none
  | k + 1, ts =>
    if ts = [] then some [] else
      match readFormula (k + 1) ts with
      | some (a, .sep :: rest) => (readProof k rest).map (a :: ·)
      | _ => none

theorem readProof_word (p : List Fm) (k : Nat) (hk : (proofWord p).length ≤ k) :
    readProof k (proofWord p) = some p := by
  induction p generalizing k with
  | nil => cases k <;> simp [proofWord, readProof]
  | cons a p ih =>
    rw [proofWord, List.length_append, word_length, List.length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      have hne : word a ++ .sep :: proofWord p ≠ [] := by simp
      rw [proofWord, readProof, if_neg hne, readFormula_word _ _ _ (by omega)]
      simp [ih k (by omega)]

def formulaCandidate (n : Nat) : Option Fm := do
  let ts ← unpack n
  let (a, []) ← readFormula ts.length ts | none
  return a

def proofCandidate (n : Nat) : Option (List Fm) := do
  let ts ← unpack n
  readProof ts.length ts

theorem formulaCandidate_code (a : Fm) : formulaCandidate (code a) = some a := by
  have h := readFormula_word a [] a.len (Nat.le_refl _)
  rw [List.append_nil] at h
  simp [formulaCandidate, code, h]

theorem proofCandidate_code (p : List Fm) : proofCandidate (proofCode p) = some p := by
  have h := readProof_word p (proofWord p).length (Nat.le_refl _)
  simp only [proofCandidate, proofCode, unpack_pack]
  exact h

private def canonical {α : Type} (encode : α → Nat) (read : Nat → Option α)
    (n : Nat) : Option α :=
  match read n with
  | some x => if encode x = n then some x else none
  | none => none

private theorem canonical_iff {α : Type} (encode : α → Nat) (read : Nat → Option α)
    (hr : ∀ x, read (encode x) = some x) (n : Nat) (a : α) :
    canonical encode read n = some a ↔ encode a = n := by
  constructor
  · unfold canonical
    cases read n with
    | none => simp
    | some x =>
      by_cases h : encode x = n
      · simp only [if_pos h, Option.some.injEq]
        rintro rfl
        exact h
      · simp [h]
  · rintro rfl
    simp [canonical, hr]

def decodeFormula : Nat → Option Fm := canonical code formulaCandidate
def decodeProof : Nat → Option (List Fm) := canonical proofCode proofCandidate

@[simp] theorem decodeFormula_iff {n : Nat} {a : Fm} :
    decodeFormula n = some a ↔ code a = n :=
  canonical_iff code formulaCandidate formulaCandidate_code n a

@[simp] theorem decodeProof_iff {n : Nat} {p : List Fm} :
    decodeProof n = some p ↔ proofCode p = n :=
  canonical_iff proofCode proofCandidate proofCandidate_code n p

theorem decodeFormula_code (a : Fm) : decodeFormula (code a) = some a :=
  decodeFormula_iff.mpr rfl

theorem decodeProof_code (p : List Fm) : decodeProof (proofCode p) = some p :=
  decodeProof_iff.mpr rfl

end SIT.Decode
