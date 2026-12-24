import Bridge.Names
import SIT.SharpNameAccess
import SIT.SharpEmit
import SIT.SharpCountedForm

/-! Literal equations for the unwrapped holes used by stable name templates. -/
namespace SIT.Sharp.Recast.Names
variable [View]
open Sharp.Names (Layout Index reveal)
open QNames FragModal Semantics Words Form
noncomputable section

section
open FragModal.Model
variable {m : Model T0}

omit [View] in
private theorem print_prefix (W : List Nat) (f : Bool → m.R.Word) (A : F) :
    print hasWords f ((fol Bool).prefix W A) =
      FragWord.Word.cat (m.laws hasWords) (m.R.word (headers W)) (print hasWords f A) := by
  induction W with
  | nil => exact ((m.wordStream hasWords).leftId _).symm
  | cons i is ih =>
    change print hasWords f (.all i ((fol Bool).prefix is A)) = _
    rw [print,ih,headers,literal_cons hasWords .all (varWord i ++ headers is),
      literal_append hasWords,FragWord.Word.cat_assoc,FragWord.Word.cat_assoc]

private theorem print_digit (W : List Nat) (f : Bool → m.R.Word) (i d : Bool) :
    print hasWords f ((raw i d).subst (SIT.pass W 0)) =
      FragWord.Word.cat (m.laws hasWords) (m.R.word (part W d)) (f i) := by
  let cat := FragWord.Word.cat (R:=m.R) (m.laws hasWords)
  have negAll : m.R.word [.neg,.all] = cat (m.R.word [.neg]) (m.R.word [.all]) :=
    FragWord.word_append m.R (m.laws hasWords) [.neg] [.all]
  have cn : m.R.word [.neg,.neg,.imp] =
      cat (m.R.word [.neg]) (cat (m.R.word [.neg]) (m.R.word [.imp])) :=
    (FragWord.word_append m.R (m.laws hasWords) [.neg] [.neg,.imp]).trans
      (congrArg (cat (m.R.word [.neg]))
        (FragWord.word_append m.R (m.laws hasWords) [.neg] [.imp]))
  have hf : SIT.pass W 0 i 2 = all 0 (imp (Form.eq 0 2) (prev W i)) := rfl
  simp only [raw,ex,conj,subst,subst_embed,hf,part,literal_append hasWords,negAll,cn,cat,
    FragWord.Word.cat_assoc,print,print_embed,Form.eq,Words.word,prev,print_prefix]

end

variable {m : World} {z b r i j a : m.D} {u v w x : m.R.Word} {d : Bool} {W : List Nat}

def wrappedWord (W : List Nat) (x : m.R.Word) := m.R.word (headers W) ⋄ x
def nextWord (W : List Nat) (d : Bool) (x : m.R.Word) := m.R.word (part W d) ⋄ x

omit [View] in
theorem print_prev (W : List Nat) (f : Bool → m.R.Word) (i : Bool) :
    Syntax.printed f (prev W i) = wrappedWord W (f i) :=
  print_prefix (m:=m.target) W f (.hole i 0)

theorem print_body (W : List Nat) (f : Bool → m.R.Word) (i d : Bool) :
    Syntax.printed f (body W i d) = wrappedWord W (nextWord W d (f i)) := by
  unfold Syntax.printed body
  rw [print_prefix,print_digit]
  rfl

theorem print_next (W : List Nat) (f : Bool → m.R.Word) (i d : Bool) :
    Syntax.printed f ((raw i d).subst (SIT.pass W 0)) = nextWord W d (f i) :=
  print_digit (m:=m.target) W f i d

theorem wrap_step (W : List Nat) (d : Bool) (x : m.R.Word) :
    wrappedWord W (nextWord W d x) = m.R.word (headPart W d) ⋄ wrappedWord W x := by
  unfold wrappedWord nextWord
  have cat (a b : List Tok) : m.R.word (a++b) = m.R.word a ⋄ m.R.word b :=
    FragWord.word_append m.R m.ind a b
  rw [← assoc,← cat,
    show headers W ++ part W d = headPart W d ++ headers W by
      simp [part,headPart,List.append_assoc],cat]
  exact assoc ..

def Raw (W : List Nat) (m : World) (z b r i : m.D) (x : m.R.Word) :=
  (layout W).Prints m z b r i (wrappedWord W x)

variable (g : Budget.Block m.h (m.O.len z) b r)
include g

theorem Raw.unique (le : m.O.le (m.O.len i) b) (h : Raw W m z b r i u)
    (f : Raw W m z b r i v) : u=v :=
  m.stream.leftCancel (Layout.Prints.unique g le h f)

theorem Raw.start (W : List Nat) :
    Raw W m z b r m.O.zero (m.R.word (word initialBody)) := by
  have h := Layout.Prints.start g (layout W)
  change (layout W).Prints m z b r m.O.zero
    (m.R.word (word (QNames.base W))) at h
  rw [QNames.base,word_wrap,FragWord.word_append m.R m.ind] at h
  exact h

theorem Raw.next (ne : i ≠ m.O.zero) (le : m.O.le (m.O.len i) b)
    (hd : d=true ↔ Bit m.O i m.O.zero) (h : Raw W m z b r (m.O.half i) u) :
    Raw W m z b r i (nextWord W d u) := by
  unfold Raw
  rw [wrap_step]
  exact Layout.Prints.digit g ne le hd h

theorem Raw.total (W : List Nat) (le : m.O.le (m.O.len i) b) :
    ∃ u, Raw W m z b r i u := by
  by_cases e : i=m.O.zero
  · subst i
    exact ⟨_,Raw.start g W⟩
  obtain ⟨d,hd,_⟩ := reveal m.h i m.O.zero
  have ls : m.O.le (m.O.len (m.O.half i)) b := by
    rw [← len_half m.h e] at le
    exact m.h.discrete.trans (le_add m.h _ _) le
  obtain ⟨w,hw⟩ := Layout.Prints.total g (layout W) ls
  have h := hw.digit g e le hd
  have he : headPart W d = headers W ++ (headPart [] d) := by
    simp [headPart,headers,List.append_assoc]
  change (layout W).Prints m z b r i (m.R.word (headPart W d) ⋄ w) at h
  rw [he,FragWord.word_append m.R m.ind] at h
  change (layout W).Prints m z b r i ((m.R.word (headers W) ⋄ m.R.word (headPart [] d)) ⋄ w) at h
  rw [assoc] at h
  exact ⟨_,h⟩

end
end SIT.Sharp.Recast.Names
