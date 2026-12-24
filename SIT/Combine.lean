import SIT.CodeCheck

/-!
# Numerical modus ponens

The two input proofs are concatenated in order, then the conclusion and a
separator are appended. The numerical operation uses only the input numbers,
their highest set bits and arithmetic. Its correctness is an external theorem
over Lean naturals.
-/

namespace SIT.Combine
open Words Checker

/-- The sentinel bit, interpreted as a power of two. -/
def shift (x : Nat) : Nat := 2 ^ x.log2

/-- Place the second word at the first sentinel, counting the overlap once. -/
def concat (x y : Nat) : Nat := x + shift x * (y - 1)

/-- Prefix token 8 is implication. -/
def impCode (a c : Nat) : Nat := 8 + 16 * concat a c

/-- A separator has digit 13 and its own sentinel, hence code 29. -/
def proofEnd (c : Nat) : Nat := concat c 29

/-- Inputs are the proof of A → B, the proof of A, and the formula code of B. -/
def mp (p q c : Nat) : Nat := concat (concat p q) (proofEnd c)

theorem shift_le {x : Nat} (hx : 0 < x) : shift x ≤ x :=
  Nat.log2_self_le (Nat.ne_of_gt hx)

theorem shift_spec {x : Nat} (hx : 0 < x) :
    ∃ i ≤ x, shift x = 2 ^ i ∧ shift x ≤ x ∧ x < shift x * 2 := by
  refine ⟨x.log2, Nat.log2_le_self x, rfl, shift_le hx, ?_⟩
  rw [shift, ← Nat.pow_succ]
  exact Nat.lt_log2_self

theorem shift_pack (s : List Tok) : shift (pack s) = 16 ^ s.length := by
  rw [shift, pack_log2, Nat.pow_mul]

theorem concat_pack (s t : List Tok) : concat (pack s) (pack t) = pack (s ++ t) := by
  rw [concat, shift_pack, Nat.mul_sub, Nat.mul_one]
  have h := pack_append s t
  have hle := Nat.le_mul_of_pos_right (16 ^ s.length) (pack_pos t)
  omega

@[simp] theorem concat_proofCode (r s : List Fm) :
    concat (proofCode r) (proofCode s) = proofCode (r ++ s) := by
  simp only [proofCode, proofWord_append, concat_pack]

@[simp] theorem impCode_code (A B : Fm) :
    impCode (code A) (code B) = code (A.imp B) := by
  simp only [impCode, code, word, pack, digit, concat_pack]

@[simp] theorem proofEnd_code (B : Fm) : proofEnd (code B) = proofCode [B] := by
  exact concat_pack (word B) [.sep]

@[simp] theorem mp_encode (r s : List Fm) (B : Fm) :
    mp (proofCode r) (proofCode s) (code B) = proofCode ((r ++ s) ++ [B]) := by
  rw [mp, proofEnd_code, concat_proofCode, concat_proofCode]

/-! ## Explicit size bounds -/

theorem concat_pos {x : Nat} (hx : 0 < x) (y : Nat) : 0 < concat x y :=
  Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)

theorem concat_le {x y : Nat} (hx : 0 < x) (hy : 0 < y) : concat x y ≤ x * y := by
  calc
    concat x y ≤ x + x * (y - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (shift_le hx)) _
    _ = x * (1 + (y - 1)) := by rw [Nat.mul_add, Nat.mul_one]
    _ = x * y := by rw [Nat.add_sub_of_le hy]

theorem proofEnd_le {c : Nat} (hc : 0 < c) : proofEnd c ≤ c * 29 :=
  concat_le hc (by decide)

theorem mp_le {p q c : Nat} (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    mp p q c ≤ p * q * (c * 29) :=
  Nat.le_trans (concat_le (concat_pos hp q) (concat_pos hc 29))
    (Nat.mul_le_mul (concat_le hp hq) (proofEnd_le hc))

/-! ## Correctness for the executable checker -/

variable {b : List Fm} {A B : Fm} {p q : Nat}

theorem mp_correct (hp : checkCode b p (code (A.imp B)) = true)
    (hq : checkCode b q (code A) = true) :
    checkCode b (mp p q (code B)) (code B) = true := by
  obtain ⟨r, rfl, dr⟩ := Bound.check_code_iff.mp (checkCode_iff.mp hp)
  obtain ⟨s, rfl, ds⟩ := Bound.check_code_iff.mp (checkCode_iff.mp hq)
  rw [mp_encode, checkCode_iff, Bound.check_code_iff]
  refine ⟨_, rfl, (dr.append_independent ds).snoc (.mp (a := A) (by simp) ?_)⟩
  simp [H]

/-- For fixed A and B the coefficient is constant and the bound is bilinear. -/
theorem mp_bounded (hp : checkCode b p (code (A.imp B)) = true)
    (hq : checkCode b q (code A) = true) :
    ∃ r ≤ p * q * (code B * 29), checkCode b r (code B) = true := by
  have h₁ := checkCode_lt hp
  have h₂ := checkCode_lt hq
  exact ⟨mp p q (code B), mp_le (by omega) (by omega) (pack_pos _), mp_correct hp hq⟩

/-- The implication already contains both the conclusion and at least
two other tokens. This absorbs the separator and its sentinel. -/
theorem proofEnd_lt_imp (A B : Fm) : proofEnd (code B) < code (A.imp B) := by
  have ha : 0 < A.len := by
    cases A <;> simp [Form.len, Atom.len] <;> omega
  rw [proofEnd_code]
  apply Nat.lt_of_lt_of_le (Bound.proofCode_cost [B]).2
  apply Nat.le_trans _ (code_bounds (A.imp B)).1
  apply Nat.pow_le_pow_right (by decide)
  rw [Replay.cost_single, weight, Form.len]
  omega

/-- A second bound has no parameter depending on either formula. -/
theorem mp_uniform (hp : checkCode b p (code (A.imp B)) = true)
    (hq : checkCode b q (code A) = true) :
    mp p q (code B) ≤ p * q * p ∧ checkCode b (mp p q (code B)) (code B) = true := by
  have h₁ := checkCode_lt hp
  have h₂ := checkCode_lt hq
  have hp' : 0 < p := by omega
  have hq' : 0 < q := by omega
  have he := Nat.lt_trans (proofEnd_lt_imp A B) h₁
  have hc : 0 < proofEnd (code B) := concat_pos (pack_pos _) _
  exact ⟨Nat.le_trans (concat_le (concat_pos hp' q) hc)
    (Nat.mul_le_mul (concat_le hp' hq') (Nat.le_of_lt he)), mp_correct hp hq⟩

end SIT.Combine
