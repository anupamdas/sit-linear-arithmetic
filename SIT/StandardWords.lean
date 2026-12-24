import SIT.WordModel
import SIT.Header

/-!
# Standard words and splitting at the final line

Standard finite token lists embed into each model's monoid of radix words.
A word of standard code need not consist of legal tokens. Splitting such
a word at its final separator uses descent on the code alone.
-/

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D} (R : RingOps M)

/-- The radix word corresponding to a finite list of tokens. -/
def word (ts : List Words.Tok) : R.Word where
  scale := R.emb (Header.scale ts)
  raw := R.emb (Header.raw ts)
  radix := (R.radix_standard _).mpr ((StringArithmetic.pow16_iff _).mpr ⟨ts.length, rfl⟩)
  small := by
    apply (R.lt_emb _ _).mpr
    have h := (Words.pack_bounds ts).2
    rw [Nat.pow_succ, Nat.pow_mul] at h
    change Words.pack ts < Header.scale ts * 2 at h
    have := Header.raw_add_scale ts
    omega

theorem word_scale (ts : List Words.Tok) : (R.word ts).scale = R.emb (Header.scale ts) := rfl

theorem word_raw (ts : List Words.Tok) : (R.word ts).raw = R.emb (Header.raw ts) := rfl

theorem word_code (ts : List Words.Tok) : (R.word ts).code = R.emb (Words.pack ts) := by
  rw [Word.code, R.word_raw, R.word_scale, R.add_emb, Header.raw_add_scale]

theorem word_inj {s t : List Words.Tok} (h : R.word s = R.word t) : s = t := by
  apply Words.pack_inj
  apply R.inj
  rw [← R.word_code, ← R.word_code, h]

theorem word_empty : R.word [] = Word.empty R := rfl

theorem word_sep : R.word [.sep] = Word.sep R := rfl

variable (ind : M.Induction)

theorem word_append (s t : List Words.Tok) :
    R.word (s ++ t) = (R.stream ind).cat (R.word s) (R.word t) := by
  apply Word.ext
  · change R.emb (Header.scale (s ++ t)) = R.mulFn (R.emb (Header.scale s)) (R.emb (Header.scale t))
    rw [R.mul_emb, Header.scale_append]
  · change R.emb (Header.raw (s ++ t)) =
      R.block (R.emb (Header.scale s)) (R.emb (Header.raw s)) (R.emb (Header.raw t))
    rw [block, R.mul_emb, R.add_emb, Header.raw_append]

theorem proof_break (p : List Fm) : (R.stream ind).breakAt (R.word (Words.proofWord p)) := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    rw [Words.proofWord, show Words.Tok.sep :: Words.proofWord p = [.sep] ++ Words.proofWord p from rfl,
      ← List.append_assoc, R.word_append, R.word_append]
    exact (R.stream ind).break_cat (Or.inr ⟨_, rfl⟩) ih

private theorem var_no_sep (x : Nat) : Words.Tok.sep ∉ Words.varWord x := by
  induction x <;> simp_all [Words.varWord]

private theorem atom_no_sep (a : Atom) : Words.Tok.sep ∉ Words.atomWord a := by
  cases a <;> simp [Words.atomWord, var_no_sep]

private theorem form_no_sep (a : Fm) : Words.Tok.sep ∉ Words.word a := by
  induction a with
  | hole i => cases i
  | _ => simp_all [Words.word, atom_no_sep, var_no_sep]

theorem token_clean {t : Words.Tok} (hne : t ≠ .sep) :
    (R.stream ind).clean (R.word [t]) := by
  rintro ⟨u, v, h⟩
  have hle : M.le (R.word [.sep]).code (R.word [t]).code := by
    rw [h, R.word_sep]
    exact R.trans (Word.right_le_cat_code ind u (Word.sep R))
      (Word.left_le_cat_code ind _ v)
  rw [R.word_code, R.word_code] at hle
  have hlt : Words.pack [t] < Words.pack [.sep] := by cases t <;> first | decide | contradiction
  exact (Nat.not_le_of_lt hlt) ((R.le _ _).mp hle)

theorem clean_of_no_sep {ts : List Words.Tok} (h : Words.Tok.sep ∉ ts) :
    (R.stream ind).clean (R.word ts) := by
  induction ts with
  | nil => exact (R.stream ind).clean_empty
  | cons t ts ih =>
    have hne : t ≠ .sep := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    have ht : Words.Tok.sep ∉ ts := fun ha => h (List.mem_cons.mpr (Or.inr ha))
    rw [show t :: ts = [t] ++ ts from rfl, R.word_append]
    exact (R.stream ind).clean_cat (R.token_clean ind hne) (ih ht)

theorem word_clean (a : Fm) :
    (R.stream ind).clean (R.word (Words.word a)) :=
  R.clean_of_no_sep ind (form_no_sep a)

/-- A finite descent on the standard code suffices even if the word is not
the encoding of any token list. -/
theorem split_last {w : R.Word} {n : Nat} (h : w.code = R.emb n) :
    ∃ r a, (R.stream ind).breakAt r ∧ (R.stream ind).clean a ∧ w = (R.stream ind).cat r a := by
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases hc : (R.stream ind).clean w
    · exact ⟨_, w, Or.inl rfl, hc, ((R.stream ind).leftId _).symm⟩
    obtain ⟨u, v, hw⟩ := Classical.byContradiction hc
    have hne : (R.stream ind).cat u (R.stream ind).sep ≠ (R.stream ind).empty :=
      fun he => (R.stream ind).nonempty ((R.stream ind).unit he).2
    have hlt : R.LT v.code (R.emb n) := by
      rw [← h, hw]
      exact Word.right_lt_cat_code ind _ _ hne
    obtain ⟨m, _, hm⟩ := R.small _ _ (R.le_of_lt hlt)
    have hl : m < n := (R.lt_emb _ _).mp (hm ▸ hlt)
    obtain ⟨r, a, hr, ha, hv⟩ := ih m hl hm
    exact ⟨_, a, (R.stream ind).break_cat (Or.inr ⟨u, rfl⟩) hr, ha,
      by rw [hw, hv, ← (R.stream ind).assoc]⟩

end SIT.Semantics.RingOps
