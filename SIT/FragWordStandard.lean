import SIT.FragWord
import SIT.StandardWords

/-!
# Embedding the original finite proof language in weak model streams

The word encoding is inherited from StandardWords.lean. A split of a
standard word is obtained by descent on its standard natural code.
-/
namespace SIT.FragWord
open Semantics RingOps
variable {D : Type} {M : Str D} (R : RingOps M)
variable (ind : Laws M)

theorem word_append (s t : List Words.Tok) :
    R.word (s ++ t) = (FragWord.stream R ind).cat (R.word s) (R.word t) := by
  apply RingOps.Word.ext
  · change R.emb (Header.scale (s ++ t)) = R.mulFn (R.emb (Header.scale s)) (R.emb (Header.scale t))
    rw [R.mul_emb, Header.scale_append]
  · change R.emb (Header.raw (s ++ t)) =
      R.block (R.emb (Header.scale s)) (R.emb (Header.raw s)) (R.emb (Header.raw t))
    rw [block, R.mul_emb, R.add_emb, Header.raw_append]

theorem proof_break (p : List Fm) : (FragWord.stream R ind).breakAt (R.word (Words.proofWord p)) := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    rw [Words.proofWord, show Words.Tok.sep :: Words.proofWord p = [.sep] ++ Words.proofWord p from rfl,
      ← List.append_assoc, FragWord.word_append R, FragWord.word_append R]
    exact (FragWord.stream R ind).break_cat (Or.inr ⟨_, rfl⟩) ih

private theorem var_no_sep (x : Nat) : Words.Tok.sep ∉ Words.varWord x := by
  induction x <;> simp_all [Words.varWord]

private theorem atom_no_sep (a : Atom) : Words.Tok.sep ∉ Words.atomWord a := by
  cases a <;> simp [Words.atomWord, var_no_sep]

private theorem form_no_sep (a : Fm) : Words.Tok.sep ∉ Words.word a := by
  induction a with
  | hole i => cases i
  | _ => simp_all [Words.word, atom_no_sep, var_no_sep]

theorem token_clean {t : Words.Tok} (hne : t ≠ .sep) :
    (FragWord.stream R ind).clean (R.word [t]) := by
  rintro ⟨u, v, h⟩
  have hle : M.le (R.word [.sep]).code (R.word [t]).code := by
    rw [h, R.word_sep]
    exact R.trans (Word.right_le_cat_code ind u (RingOps.Word.sep R))
      (Word.left_le_cat_code ind _ v)
  rw [R.word_code, R.word_code] at hle
  have hlt : Words.pack [t] < Words.pack [.sep] := by cases t <;> first | decide | contradiction
  exact (Nat.not_le_of_lt hlt) ((R.le _ _).mp hle)

theorem clean_of_no_sep {ts : List Words.Tok} (h : Words.Tok.sep ∉ ts) :
    (FragWord.stream R ind).clean (R.word ts) := by
  induction ts with
  | nil => exact (FragWord.stream R ind).clean_empty
  | cons t ts ih =>
    have hne : t ≠ .sep := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    have ht : Words.Tok.sep ∉ ts := fun ha => h (List.mem_cons.mpr (Or.inr ha))
    rw [show t :: ts = [t] ++ ts from rfl, FragWord.word_append R]
    exact (FragWord.stream R ind).clean_cat (FragWord.token_clean R ind hne) (ih ht)

theorem word_clean (a : Fm) :
    (FragWord.stream R ind).clean (R.word (Words.word a)) :=
  FragWord.clean_of_no_sep R ind (form_no_sep a)

/-- A finite descent on the standard code suffices even if the word is not
the encoding of any token list. -/
theorem split_last {w : R.Word} {n : Nat} (h : w.code = R.emb n) :
    ∃ r a, (FragWord.stream R ind).breakAt r ∧ (FragWord.stream R ind).clean a ∧ w = (FragWord.stream R ind).cat r a := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases hc : (FragWord.stream R ind).clean w
    · exact ⟨_, w, Or.inl rfl, hc, ((FragWord.stream R ind).leftId _).symm⟩
    obtain ⟨u, v, hw⟩ := Classical.byContradiction hc
    have hne : (FragWord.stream R ind).cat u (FragWord.stream R ind).sep ≠ (FragWord.stream R ind).empty :=
      fun he => (FragWord.stream R ind).nonempty ((FragWord.stream R ind).unit he).2
    have hlt : R.LT v.code (R.emb n) := by
      rw [← h, hw]
      exact Word.right_lt_cat_code ind _ _ hne
    obtain ⟨m, _, hm⟩ := R.small _ _ (R.le_of_lt hlt)
    have hl : m < n := (R.lt_emb _ _).mp (hm ▸ hlt)
    obtain ⟨r, a, hr, ha, hv⟩ := ih m hl hm
    exact ⟨_, a, (FragWord.stream R ind).break_cat (Or.inr ⟨u, rfl⟩) hr, ha,
      by rw [hw, hv, ← (FragWord.stream R ind).assoc]⟩

end SIT.FragWord
