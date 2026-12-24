import SIT.StandardWords
import SIT.Labels
import SIT.ProofGrammar

/-!
# Agreement with finite Hilbert proofs

Only the behavior of the three labels on standard codes is assumed.
All fragments of a standard proof word are standard by the initial
segment property. Consequently the stream checker sees exactly the
ordinary Hilbert proofs on standard inputs, in every model.
-/

namespace SIT.Semantics.RingOps
open Replay Words

variable {D : Type} {M : Str D} (R : RingOps M)

/-- Agreement on standard inputs with the grammatical and axiom tests. -/
structure Anchors (L : Lines.Labels R.Word) : Prop where
  form : ∀ {w : R.Word} {n : Nat}, w.code = R.emb n → (L.form w ↔ Grammar.FormCode n)
  ax : ∀ {w : R.Word} {n : Nat}, w.code = R.emb n → (L.ax w ↔ Schema.AxCode n)
  name : ∀ {w : R.Word} {n : Nat}, w.code = R.emb n → (L.name w ↔ StringArithmetic.IsVar n)
  impTag : L.impTag = R.word [.imp]
  allTag : L.allTag = R.word [.all]

variable (ind : M.Induction)

theorem word_snoc (r : List Fm) (A : Fm) :
    R.word (proofWord (r ++ [A])) =
      (R.stream ind).cat
        ((R.stream ind).cat (R.word (proofWord r)) (R.word (Words.word A))) (R.stream ind).sep := by
  rw [proofWord_append, R.word_append ind, (R.stream ind).assoc]
  exact congrArg ((R.stream ind).cat (R.word (proofWord r)))
    (R.word_append ind (Words.word A) [.sep])

theorem member_iff (r : List Fm) (u : R.Word) :
    (R.stream ind).member (R.word (proofWord r)) u ↔
      ∃ A ∈ r, u = R.word (Words.word A) := by
  rw [← List.reverse_reverse r]
  generalize r.reverse = s
  induction s with
  | nil =>
    constructor
    · rintro ⟨t, ht⟩
      exact False.elim ((R.stream ind).no_segment_empty ht)
    · simp
  | cons A s ih =>
    rw [List.reverse_cons, R.word_snoc ind, (R.stream ind).member_snoc_iff
      (R.proof_break ind s.reverse) (R.word_clean ind A), ih]
    constructor
    · rintro (⟨B, hB, hu⟩ | hu)
      · exact ⟨B, List.mem_append_left _ hB, hu⟩
      · exact ⟨A, by simp, hu⟩
    · rintro ⟨B, hB, hu⟩
      rcases List.mem_append.mp hB with h | h
      · exact Or.inl ⟨B, h, hu⟩
      · obtain rfl := List.mem_singleton.mp h
        exact Or.inr hu

theorem member_word_iff (r : List Fm) (A : Fm) :
    (R.stream ind).member (R.word (proofWord r)) (R.word (Words.word A)) ↔ A ∈ r := by
  rw [R.member_iff]
  constructor
  · rintro ⟨B, hB, he⟩
    exact Words.word_inj (R.word_inj he) ▸ hB
  · exact fun h => ⟨A, h, rfl⟩

variable {L : Lines.Labels R.Word} (anchors : R.Anchors L)
include anchors

theorem word_imp (A B : Fm) :
    R.word (Words.word (.imp A B)) =
      (R.stream ind).cat L.impTag ((R.stream ind).cat
        (R.word (Words.word A)) (R.word (Words.word B))) := by
  rw [anchors.impTag, ← R.word_append, ← R.word_append]
  rfl

theorem word_all (x : Nat) (A : Fm) :
    R.word (Words.word (.all x A)) =
      (R.stream ind).cat L.allTag ((R.stream ind).cat
        (R.word (varWord x)) (R.word (Words.word A))) := by
  rw [anchors.allTag, ← R.word_append, ← R.word_append]
  rfl

include ind in
theorem form_standard {w : R.Word} {n : Nat} (hw : w.code = R.emb n) (h : L.form w) :
    ∃ A : Fm, w = R.word (Words.word A) := by
  obtain ⟨A, rfl⟩ := (anchors.form hw).mp h
  exact ⟨A, Word.code_inj ind (hw.trans (R.word_code _).symm)⟩

include ind in
theorem name_standard {w : R.Word} {n : Nat} (hw : M.le w.code (R.emb n)) (h : L.name w) :
    ∃ x : Nat, w = R.word (varWord x) := by
  obtain ⟨m, _, hm⟩ := R.small _ _ hw
  obtain ⟨x, rfl⟩ := (StringArithmetic.isVar_iff m).mp ((anchors.name hm).mp h)
  exact ⟨x, Word.code_inj ind (hm.trans (R.word_code _).symm)⟩

theorem ok_iff (r : List Fm) (A : Fm) :
    (R.stream ind).ok L (R.word (proofWord r)) (R.word (Words.word A)) ↔
      Step (H Arithmetic.base Empty) r A := by
  constructor
  · rintro ⟨_, ha | ⟨u, hu, hi⟩ | ⟨v, u, hv, hu, he⟩⟩
    · obtain ⟨B, hB, hax⟩ := (anchors.ax (R.word_code _)).mp ha
      obtain rfl := Words.code_inj (b := A) hB
      exact .ax hax
    · obtain ⟨B, hB, rfl⟩ := (R.member_iff ind _ _).mp hu
      rw [← R.word_imp ind anchors, R.member_word_iff] at hi
      exact .mp hB hi
    · have hle : M.le v.code (R.emb (code A)) := by
        unfold code
        rw [← R.word_code, he]
        exact R.trans (Word.left_le_cat_code ind v u) (Word.right_le_cat_code ind _ _)
      obtain ⟨x, rfl⟩ := R.name_standard ind anchors hle hv
      obtain ⟨B, hB, rfl⟩ := (R.member_iff ind _ _).mp hu
      rw [← R.word_all ind anchors] at he
      rw [Words.word_inj (R.word_inj he)]
      exact .gen x hB
  · intro h
    refine ⟨(anchors.form (R.word_code _)).mpr ⟨A, rfl⟩, ?_⟩
    cases h with
    | ax ha => exact Or.inl ((anchors.ax (R.word_code _)).mpr ⟨_, rfl, ha⟩)
    | @mp B A hb hi =>
      exact Or.inr (Or.inl ⟨_, (R.member_word_iff ind r B).mpr hb,
        by rw [← R.word_imp ind anchors, R.member_word_iff]; exact hi⟩)
    | @gen B x hb =>
      exact Or.inr (Or.inr ⟨_, _, (anchors.name (R.word_code _)).mpr
        ((StringArithmetic.isVar_iff _).mpr ⟨x, rfl⟩),
        (R.member_word_iff ind r B).mpr hb, R.word_all ind anchors x B⟩)

theorem good_of_derivation {r : List Fm} (d : Derivation (H Arithmetic.base Empty) [] r) :
    (R.stream ind).good ((R.stream ind).ok L) (R.word (proofWord r)) := by
  induction d with
  | nil => exact (R.stream ind).good_empty
  | @snoc r A _ hs ih =>
    rw [R.word_snoc ind]
    exact (R.stream ind).good_snoc ih (R.word_clean ind A) ((R.ok_iff ind anchors r A).mpr hs)

/-- Read the final line once a derivation has been recovered for its prefix. -/
private theorem read_last {r : List Fm} {u : R.Word} {m : Nat}
    (d : Derivation (H Arithmetic.base Empty) [] r) (hu : u.code = R.emb m)
    (hc : (R.stream ind).clean u)
    (hg : (R.stream ind).good ((R.stream ind).ok L)
      ((R.stream ind).cat ((R.stream ind).cat (R.word (proofWord r)) u) (R.stream ind).sep)) :
    ∃ A : Fm, u = R.word (Words.word A) ∧
      Derivation (H Arithmetic.base Empty) [] (r ++ [A]) := by
  have ho := hg.2 (R.word (proofWord r)) u ⟨R.proof_break ind r, hc,
    (R.stream ind).empty, ((R.stream ind).rightId _).symm⟩
  obtain ⟨A, rfl⟩ := R.form_standard ind anchors hu ho.1
  exact ⟨A, rfl, d.snoc ((R.ok_iff ind anchors r A).mp ho)⟩

theorem good_standard_iff {w : R.Word} {n : Nat} (hw : w.code = R.emb n) :
    (R.stream ind).good ((R.stream ind).ok L) w ↔
      ∃ r : List Fm, w = R.word (proofWord r) ∧ Derivation (H Arithmetic.base Empty) [] r := by
  constructor
  · intro hg
    induction n using Nat.strongRecOn generalizing w with
    | ind n ih =>
      rcases hg.1 with h0 | ⟨t, he⟩
      · exact ⟨[], h0, .nil⟩
      have ht : R.LT t.code (R.emb n) := by
        rw [← hw, he]
        exact Word.left_lt_cat_code ind _ _ (Word.sep_ne_empty R)
      obtain ⟨m, _, hm⟩ := R.small _ _ (R.le_of_lt ht)
      obtain ⟨r, u, hr, hc, rfl⟩ := R.split_last ind hm
      have hlt := R.lt_of_le_of_lt (Word.left_le_cat_code ind r u) ht
      obtain ⟨j, _, hj⟩ := R.small _ _ (R.le_of_lt hlt)
      have hjn := (R.lt_emb j n).mp (hj ▸ hlt)
      rw [he] at hg
      obtain ⟨s, rfl, d⟩ := ih j hjn hj ((R.stream ind).good_of_snoc hr hg)
      obtain ⟨k, _, hk⟩ := R.small _ _ (R.trans (Word.right_le_cat_code ind _ u) (R.le_of_lt ht))
      obtain ⟨A, rfl, ds⟩ := R.read_last ind anchors d hk hc hg
      exact ⟨s ++ [A], he.trans (R.word_snoc ind s A).symm, ds⟩
  · rintro ⟨r, rfl, d⟩
    exact R.good_of_derivation ind anchors d

/-- The standard graph of stream acceptance is exactly the finite check. -/
theorem accept_iff (p a : Nat) :
    (∃ w b : R.Word, w.code = R.emb p ∧ b.code = R.emb a ∧ (R.stream ind).accept L w b) ↔
      Bound.Check Arithmetic.base p a := by
  constructor
  · rintro ⟨w, b, hw, hb, hg, hc, r, hr, rfl⟩
    have hle : M.le r.code (R.emb p) := by
      rw [← hw]
      exact R.trans (Word.left_le_cat_code ind r b) (Word.left_le_cat_code ind _ _)
    obtain ⟨m, _, hm⟩ := R.small _ _ hle
    obtain ⟨s, rfl, d⟩ := (R.good_standard_iff ind anchors hm).mp
      ((R.stream ind).good_of_snoc hr hg)
    obtain ⟨A, rfl, ds⟩ := R.read_last ind anchors d hb hc hg
    rw [← R.word_snoc ind] at hw
    exact ⟨s, A, R.inj ((R.word_code _).symm.trans hw), R.inj ((R.word_code _).symm.trans hb), ds⟩
  · rintro ⟨r, A, rfl, rfl, d⟩
    refine ⟨R.word (proofWord (r ++ [A])), R.word (Words.word A), R.word_code _,
      R.word_code _, R.good_of_derivation ind anchors d, R.word_clean ind A,
      R.word (proofWord r), R.proof_break ind r, R.word_snoc ind r A⟩

end SIT.Semantics.RingOps
