import Blocks.SCheck
import SIT.FragModalAnchors

/-!
# Standard stream acceptance for polynomial induction

Specialized from SIT.FragModalAnchors. This separates the calculus
parameter from the axiom label and uses the same word operations.
-/
namespace Blocks.Polynomial
open SIT SIT.Replay SIT.Words SIT.Semantics
open SIT.FragModal (word_snoc member_iff member_word_iff)

variable {D : Type} {M : Str D} (R : RingOps M)

/-- Agreement on standard inputs with the grammatical and axiom tests. -/
structure Anchors (L : Lines.Labels R.Word) : Prop where
  form : ∀ {w : R.Word} {n : Nat}, w.code = R.emb n → (L.form w ↔ Grammar.FormCode n)
  ax : ∀ {w : R.Word} {n : Nat}, w.code = R.emb n → (L.ax w ↔ ∃ B : Fm, code B = n ∧ S.ax B)
  name : ∀ {w : R.Word} {n : Nat}, w.code = R.emb n → (L.name w ↔ StringArithmetic.IsVar n)
  impTag : L.impTag = R.word [.imp]
  allTag : L.allTag = R.word [.all]

variable (ind : FragWord.Laws M)


variable {L : Lines.Labels R.Word} (anchors : Anchors R L)
include anchors

theorem word_imp (A B : Fm) :
    R.word (Words.word (.imp A B)) =
      (FragWord.stream R ind).cat L.impTag ((FragWord.stream R ind).cat
        (R.word (Words.word A)) (R.word (Words.word B))) := by
  rw [anchors.impTag, ← FragWord.word_append R, ← FragWord.word_append R]
  rfl

theorem word_all (x : Nat) (A : Fm) :
    R.word (Words.word (.all x A)) =
      (FragWord.stream R ind).cat L.allTag ((FragWord.stream R ind).cat
        (R.word (varWord x)) (R.word (Words.word A))) := by
  rw [anchors.allTag, ← FragWord.word_append R, ← FragWord.word_append R]
  rfl

include ind in
theorem form_standard {w : R.Word} {n : Nat} (hw : w.code = R.emb n) (h : L.form w) :
    ∃ A : Fm, w = R.word (Words.word A) := by
  obtain ⟨A, rfl⟩ := (anchors.form hw).mp h
  exact ⟨A, FragWord.Word.code_inj ind (hw.trans (R.word_code _).symm)⟩

include ind in
theorem name_standard {w : R.Word} {n : Nat} (hw : M.le w.code (R.emb n)) (h : L.name w) :
    ∃ x : Nat, w = R.word (varWord x) := by
  obtain ⟨m, _, hm⟩ := R.small _ _ hw
  obtain ⟨x, rfl⟩ := (StringArithmetic.isVar_iff m).mp ((anchors.name hm).mp h)
  exact ⟨x, FragWord.Word.code_inj ind (hm.trans (R.word_code _).symm)⟩

theorem ok_iff (r : List Fm) (A : Fm) :
    (FragWord.stream R ind).ok L (R.word (proofWord r)) (R.word (Words.word A)) ↔
      Step S r A := by
  constructor
  · rintro ⟨_, ha | ⟨u, hu, hi⟩ | ⟨v, u, hv, hu, he⟩⟩
    · obtain ⟨B, hB, hax⟩ := (anchors.ax (R.word_code _)).mp ha
      obtain rfl := Words.code_inj (b := A) hB
      exact .ax hax
    · obtain ⟨B, hB, rfl⟩ := (member_iff R ind _ _).mp hu
      rw [← word_imp R ind anchors, member_word_iff R] at hi
      exact .mp hB hi
    · have hle : M.le v.code (R.emb (code A)) := by
        unfold code
        rw [← R.word_code, he]
        exact R.trans (FragWord.Word.left_le_cat_code ind v u) (FragWord.Word.right_le_cat_code ind _ _)
      obtain ⟨x, rfl⟩ := name_standard R ind anchors hle hv
      obtain ⟨B, hB, rfl⟩ := (member_iff R ind _ _).mp hu
      rw [← word_all R ind anchors] at he
      rw [Words.word_inj (R.word_inj he)]
      exact .gen x hB
  · intro h
    refine ⟨(anchors.form (R.word_code _)).mpr ⟨A, rfl⟩, ?_⟩
    cases h with
    | ax ha => exact Or.inl ((anchors.ax (R.word_code _)).mpr ⟨_, rfl, ha⟩)
    | @mp B A hb hi =>
      exact Or.inr (Or.inl ⟨_, (member_word_iff R ind r B).mpr hb,
        by rw [← word_imp R ind anchors, member_word_iff R]; exact hi⟩)
    | @gen B x hb =>
      exact Or.inr (Or.inr ⟨_, _, (anchors.name (R.word_code _)).mpr
        ((StringArithmetic.isVar_iff _).mpr ⟨x, rfl⟩),
        (member_word_iff R ind r B).mpr hb, word_all R ind anchors x B⟩)

theorem good_of_derivation {r : List Fm} (d : Derivation S [] r) :
    (FragWord.stream R ind).good ((FragWord.stream R ind).ok L) (R.word (proofWord r)) := by
  induction d with
  | nil => exact (FragWord.stream R ind).good_empty
  | @snoc r A _ hs ih =>
    rw [word_snoc R ind]
    exact (FragWord.stream R ind).good_snoc ih (FragWord.word_clean R ind A) ((ok_iff R ind anchors r A).mpr hs)

/-- Read the final line once a derivation has been recovered for its prefix. -/
private theorem read_last {r : List Fm} {u : R.Word} {m : Nat}
    (d : Derivation S [] r) (hu : u.code = R.emb m)
    (hc : (FragWord.stream R ind).clean u)
    (hg : (FragWord.stream R ind).good ((FragWord.stream R ind).ok L)
      ((FragWord.stream R ind).cat ((FragWord.stream R ind).cat (R.word (proofWord r)) u) (FragWord.stream R ind).sep)) :
    ∃ A : Fm, u = R.word (Words.word A) ∧
      Derivation S [] (r ++ [A]) := by
  have ho := hg.2 (R.word (proofWord r)) u ⟨FragWord.proof_break R ind r, hc,
    (FragWord.stream R ind).empty, ((FragWord.stream R ind).rightId _).symm⟩
  obtain ⟨A, rfl⟩ := form_standard R ind anchors hu ho.1
  exact ⟨A, rfl, d.snoc ((ok_iff R ind anchors r A).mp ho)⟩

theorem good_standard_iff {w : R.Word} {n : Nat} (hw : w.code = R.emb n) :
    (FragWord.stream R ind).good ((FragWord.stream R ind).ok L) w ↔
      ∃ r : List Fm, w = R.word (proofWord r) ∧ Derivation S [] r := by
  constructor
  · intro hg
    induction n using Nat.strongRecOn generalizing w with
    | ind n ih =>
      rcases hg.1 with h0 | ⟨t, he⟩
      · exact ⟨[], h0, .nil⟩
      have ht : R.LT t.code (R.emb n) := by
        rw [← hw, he]
        exact FragWord.Word.left_lt_cat_code ind _ _ (RingOps.Word.sep_ne_empty R)
      obtain ⟨m, _, hm⟩ := R.small _ _ (R.le_of_lt ht)
      obtain ⟨r, u, hr, hc, rfl⟩ := FragWord.split_last R ind hm
      have hlt := R.lt_of_le_of_lt (FragWord.Word.left_le_cat_code ind r u) ht
      obtain ⟨j, _, hj⟩ := R.small _ _ (R.le_of_lt hlt)
      have hjn := (R.lt_emb j n).mp (hj ▸ hlt)
      rw [he] at hg
      obtain ⟨s, rfl, d⟩ := ih j hjn hj ((FragWord.stream R ind).good_of_snoc hr hg)
      obtain ⟨k, _, hk⟩ := R.small _ _ (R.trans (FragWord.Word.right_le_cat_code ind _ u) (R.le_of_lt ht))
      obtain ⟨A, rfl, ds⟩ := read_last R ind anchors d hk hc hg
      exact ⟨s ++ [A], he.trans (word_snoc R ind s A).symm, ds⟩
  · rintro ⟨r, rfl, d⟩
    exact good_of_derivation R ind anchors d

/-- The standard graph of stream acceptance is exactly the finite check. -/
theorem accept_iff (p a : Nat) :
    (∃ w b : R.Word, w.code = R.emb p ∧ b.code = R.emb a ∧ (FragWord.stream R ind).accept L w b) ↔
      ∃ r A, proofCode (r ++ [A]) = p ∧ code A = a ∧ Derivation S [] (r ++ [A]) := by
  constructor
  · rintro ⟨w, b, hw, hb, hg, hc, r, hr, rfl⟩
    have hle : M.le r.code (R.emb p) := by
      rw [← hw]
      exact R.trans (FragWord.Word.left_le_cat_code ind r b) (FragWord.Word.left_le_cat_code ind _ _)
    obtain ⟨m, _, hm⟩ := R.small _ _ hle
    obtain ⟨s, rfl, d⟩ := (good_standard_iff R ind anchors hm).mp
      ((FragWord.stream R ind).good_of_snoc hr hg)
    obtain ⟨A, rfl, ds⟩ := read_last R ind anchors d hb hc hg
    rw [← word_snoc R ind] at hw
    exact ⟨s, A, R.inj ((R.word_code _).symm.trans hw), R.inj ((R.word_code _).symm.trans hb), ds⟩
  · rintro ⟨r, A, rfl, rfl, d⟩
    refine ⟨R.word (proofWord (r ++ [A])), R.word (Words.word A), R.word_code _,
      R.word_code _, good_of_derivation R ind anchors d, FragWord.word_clean R ind A,
      R.word (proofWord r), FragWord.proof_break R ind r, word_snoc R ind r A⟩

end Blocks.Polynomial
