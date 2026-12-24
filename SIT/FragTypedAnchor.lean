import SIT.FragTypedIntro
import SIT.Grammar

/-! # Decoding a typed word with a fixed standard code

This is the one place where induction on an external natural number is
appropriate. Its use is restricted to the standard anchor theorem.
-/
namespace SIT.FragScan.Grammar.Tallies
open Semantics.RingOps Words
open FragTable (Model)
variable {m : Model} {x : m.R.Word} {d : Tok} {n : Nat} {T : Tallies}

private def Real (x : m.R.Word) := ∃ A : Fm, x = m.R.word (word A)

private def Read : List Bool → m.R.Word → Prop
  | [], x => x = m.stream.empty
  | false :: bs, x => ∃ i u, x = m.R.word (varWord i) ⋄ u ∧ Read bs u
  | true :: bs, x => ∃ A : Fm, ∃ u, x = m.R.word (word A) ⋄ u ∧ Read bs u

private theorem read_args {bs : List Bool} (h : Args (T.form m) bs x)
    (le : m.R.LT x.code (m.R.emb n))
    (ih : ∀ k, k < n → ∀ w : m.R.Word, w.code = m.R.emb k → T.form m w → Real w) :
    Read bs x := by
  induction bs generalizing x with
  | nil => exact h
  | cons b bs sub =>
    obtain ⟨a,u,rfl,ha,hu⟩ := h
    have lt := m.R.lt_of_le_of_lt (FragWord.Word.left_le_cat_code m.ind a u) le
    have lt' := m.R.lt_of_le_of_lt (FragWord.Word.right_le_cat_code m.ind a u) le
    obtain ⟨k,_,hk⟩ := m.R.small _ _ (m.R.le_of_lt lt)
    rw [hk,m.R.lt_emb] at lt
    cases b
    · obtain ⟨i,rfl⟩ := (StringArithmetic.isVar_iff k).mp ((FragWord.Word.name_anchor m.ind hk).mp ha)
      exact ⟨i,u,by rw [FragWord.Word.code_inj m.ind (hk.trans (m.R.word_code _).symm)],sub hu lt'⟩
    · obtain ⟨A,rfl⟩ := ih k lt a hk ha
      exact ⟨A,u,rfl,sub hu lt'⟩

private theorem unroll (hd : d ∈ formTags) (h : Read (slots d) x) :
    Real (m.R.word [d] ⋄ x) := by
  cases d <;> simp only [slots,Read] at h
  case tick => simp [formTags] at hd
  case v => simp [formTags] at hd
  case sep => simp [formTags] at hd
  case eq =>
    obtain ⟨x,_,rfl,y,_,rfl,rfl⟩ := h
    refine ⟨.atom (.eq x y),?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case zero =>
    obtain ⟨x,_,rfl,rfl⟩ := h
    refine ⟨.atom (.zero x),?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case succ =>
    obtain ⟨x,_,rfl,y,_,rfl,rfl⟩ := h
    refine ⟨.atom (.succ x y),?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case add =>
    obtain ⟨x,_,rfl,y,_,rfl,z,_,rfl,rfl⟩ := h
    refine ⟨.atom (.add x y z),?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case mul =>
    obtain ⟨x,_,rfl,y,_,rfl,z,_,rfl,rfl⟩ := h
    refine ⟨.atom (.mul x y z),?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case le =>
    obtain ⟨x,_,rfl,y,_,rfl,rfl⟩ := h
    refine ⟨.atom (.le x y),?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case imp =>
    obtain ⟨a,_,rfl,b,_,rfl,rfl⟩ := h
    refine ⟨.imp a b,?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case neg =>
    obtain ⟨a,_,rfl,rfl⟩ := h
    refine ⟨.neg a,?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case iff =>
    obtain ⟨a,_,rfl,b,_,rfl,rfl⟩ := h
    refine ⟨.iff a b,?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case all =>
    obtain ⟨x,_,rfl,a,_,rfl,rfl⟩ := h
    refine ⟨.all x a,?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]
  case bd =>
    obtain ⟨x,_,rfl,y,_,rfl,a,_,rfl,rfl⟩ := h
    refine ⟨.bd x y a,?_⟩
    rw [rightId]
    simp only [join,← FragWord.word_append m.R m.ind,List.cons_append,List.nil_append,Words.word,atomWord,List.append_assoc]

theorem form_decode (hx : x.code = m.R.emb n) (hf : T.form m x) :
    ∃ A : Fm, x = m.R.word (word A) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨d,hd,u,rfl,hu⟩ := hf.out
    have lt := FragWord.Word.right_lt_cat_code m.ind (b := u) (a := m.R.word [d]) (One.ne rfl)
    change m.R.LT u.code (m.R.word [d] ⋄ u).code at lt
    rw [hx] at lt
    exact unroll hd (read_args hu lt (fun k hk _ h => ih k hk h))

theorem form_anchor (T : Tallies) (hx : x.code = m.R.emb n) :
    T.form m x ↔ SIT.Grammar.FormCode n := by
  constructor
  · intro hf
    obtain ⟨A,rfl⟩ := form_decode hx hf
    exact ⟨A,m.R.inj ((m.R.word_code _).symm.trans hx)⟩
  · rintro ⟨A,rfl⟩
    have e := FragWord.Word.code_inj m.ind (hx.trans (m.R.word_code (Words.word A)).symm)
    rw [e]
    exact T.form_word A

end SIT.FragScan.Grammar.Tallies
