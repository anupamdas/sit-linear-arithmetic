import SIT.StandardWords

/-!
# Long clean formulas

A word's scale determines a string of ticks with that same scale.
Appending the variable terminator gives a variable whose code exceeds
the original code. Neither step needs an exponentiation operation.
-/

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D} (R : RingOps M)

/-- Replace the payload by zeros, retaining the original sentinel. -/
def ticks (p : R.Word) : R.Word :=
  ⟨p.scale, R.emb 0, p.radix, (R.pos_iff _).mpr p.scale_ne⟩

variable (ind : M.Induction)

theorem clean_of_raw_zero {w : R.Word} (hz : w.raw = R.emb 0) :
    (R.stream ind).clean w := by
  rintro ⟨u, v, rfl⟩
  have h : R.addFn u.raw (R.mulFn u.scale (R.emb 13)) = R.emb 0 :=
    ((R.add_eq_zero _ _).mp hz).1
  have he := ((R.add_eq_zero _ _).mp h).2
  exact R.mul_ne_zero u.scale_ne (fun h => absurd (R.inj h) (by decide)) he

def longVar (p : R.Word) : R.Word :=
  (R.stream ind).cat (R.ticks p) (R.word [.v])

theorem longVar_clean (p : R.Word) :
    (R.stream ind).clean (R.longVar ind p) :=
  (R.stream ind).clean_cat (R.clean_of_raw_zero ind (w := R.ticks p) rfl)
    (R.token_clean ind (by decide))

theorem longVar_code (p : R.Word) :
    (R.longVar ind p).code = R.mulFn p.scale (R.emb 17) := by
  unfold longVar
  rw [show (R.stream ind).cat = Word.cat ind from rfl, Word.cat_code, R.word_code]
  exact R.zero_add _

theorem longVar_gt (p : R.Word) : R.LT p.code (R.longVar ind p).code := by
  rw [R.longVar_code]
  have h := R.mul_le_mul_left p.scale ((R.le 2 17).mpr (by decide))
  rw [R.mul_two] at h
  exact R.lt_of_lt_of_le p.code_lt_twice h

theorem longVar_standard (ts : List Words.Tok) :
    R.longVar ind (R.word ts) = R.word (Words.varWord ts.length) := by
  apply Word.code_inj ind
  rw [R.longVar_code, R.word_scale, R.mul_emb, R.word_code, StringArithmetic.pack_varWord,
    Nat.mul_comm]
  rfl

/-- The reflexive equation on the variable indexed by the input length. -/
def longLine (p : R.Word) : R.Word :=
  let S := R.stream ind
  let x := R.longVar ind p
  S.cat (R.word [.eq]) (S.cat x x)

theorem longLine_standard (ts : List Words.Tok) :
    R.longLine ind (R.word ts) = R.word (Words.word (Form.eq ts.length ts.length)) := by
  unfold longLine
  rw [R.longVar_standard]
  dsimp only
  rw [← R.word_append, ← R.word_append]
  rfl

theorem longLine_clean (p : R.Word) :
    (R.stream ind).clean (R.longLine ind p) :=
  (R.stream ind).clean_cat (R.token_clean ind (by decide))
    ((R.stream ind).clean_cat (R.longVar_clean ind p) (R.longVar_clean ind p))

theorem longLine_gt (p : R.Word) : R.LT p.code (R.longLine ind p).code := by
  let x := R.longVar ind p
  exact R.lt_of_lt_of_le (R.longVar_gt ind p)
    (R.trans (Word.left_le_cat_code ind x x)
      (Word.right_le_cat_code ind (R.word [.eq]) (Word.cat ind x x)))

theorem long_pair (p : R.Word) :
    ∃ u : R.Word, let S := R.stream ind
                  let v := S.cat (R.word [.imp]) (S.cat u (R.word (Words.word Form.bot)))
                  S.clean u ∧ S.clean v ∧ M.le p.code u.code ∧ M.le p.code v.code := by
  let S := R.stream ind
  let u := R.longLine ind p
  let b := R.word (Words.word Form.bot)
  have hu := R.longLine_clean ind p
  have hle := R.le_of_lt (R.longLine_gt ind p)
  exact ⟨u, hu, S.clean_cat (R.token_clean ind (by decide))
        (S.clean_cat hu (R.word_clean ind Form.bot)), hle,
      R.trans hle (R.trans (Word.left_le_cat_code ind u b)
        (Word.right_le_cat_code ind (R.word [.imp]) (S.cat u b)))⟩

end SIT.Semantics.RingOps
