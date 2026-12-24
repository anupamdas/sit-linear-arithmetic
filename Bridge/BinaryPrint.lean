import Bridge.Binary
import Bridge.NodeLayout
import Bridge.NameRaw

/-! # Exact descriptions printed by the binary replay templates -/
namespace SIT.Sharp.Recast.Binary
variable [View]
open Semantics Form Node Ordinary FragModal FragModal.Model FragModal.Replay
open QNames (prev headers)
open FragScan.Grammar (slots)
open Syntax (printed)
noncomputable section
variable {m : World}

omit [View] in
private theorem prefix_eq {n : Model T0} (W : List Nat) (f : Bool → n.R.Word) (A : F) :
    print hasWords f ((fol Bool).prefix W A) =
      FragWord.Word.cat (n.laws hasWords) (n.R.word (headers W)) (print hasWords f A) := by
  induction W with
  | nil => exact ((n.wordStream hasWords).leftId _).symm
  | cons i is ih =>
    change print hasWords f (.all i ((fol Bool).prefix is A)) = _
    rw [print,ih,headers,literal_cons hasWords .all (Words.varWord i ++ headers is),
      literal_append hasWords,FragWord.Word.cat_assoc,FragWord.Word.cat_assoc]

def combine (W : List Nat) (d : Words.Tok) (x y : m.R.Word) :=
  m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 1) ⋄ x ⋄
    m.R.word ((layout W).pre d 0) ⋄ y

theorem print_body (W : List Nat) (d : Words.Tok) (h : (slots d).length = 2)
    (f : Bool → m.R.Word) :
    printed f (wrapped W d) =
      combine W d (printed f (prev W false)) (printed f (prev W true)) := by
  unfold printed wrapped
  rw [prefix_eq]
  have av : m.R.word [.all,.v,.imp] =
      m.R.word [.all] ⋄ m.R.word (Words.varWord 0) ⋄ m.R.word [.imp] :=
    (FragWord.word_append m.R (m.ind) [.all] [.v,.imp]).trans
      (congrArg (FragWord.Word.cat (m.ind) (m.R.word [.all]))
        (FragWord.word_append m.R (m.ind) [.v] [.imp]))
  have na : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    FragWord.word_append m.R (m.ind) [.neg] [.all]
  have ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
    FragWord.word_append m.R (m.ind) [.neg] [.imp]
  have hl : SIT.pass W 0 false 2 = all 0 (imp (Form.eq 0 2) (prev W false)) := rfl
  have hr : SIT.pass W 0 true 3 = all 0 (imp (Form.eq 0 3) (prev W true)) := rfl
  have hd : (layout W).header d = QNames.headers W ++ binder 2 ++
      (binder 3 ++ [.neg,.imp] ++ Words.word (ctor d).body ++ [.neg]) := by
    change header W d = _
    rw [header,h]
  have h₁ : (layout W).pre d 1 = [.neg,.imp] ++ [.all,.v,.imp] ++
      Words.word (Form.eq 0 2) := by
    change pre d 1 = _
    rw [pre,h]
    rfl
  have h₂ : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++
      Words.word (Form.eq 0 3) := by
    change pre d 0 = _
    rw [pre,h]
    rfl
  have app (a b : List Words.Tok) : m.R.word (a ++ b) = m.R.word a ⋄ m.R.word b :=
    FragWord.word_append m.R m.ind a b
  simp only [raw,ex,conj,subst,subst_embed,hl,hr,combine,hd,h₁,h₂,binder,
    assoc,app,na,ni,av,FragWord.Word.cat_assoc,print,print_embed,Form.eq,Words.word]
  rfl

def lifted (x : m.R.Word) :=
  printed (fun _ : Unit => x) (liftPattern checker)

theorem print_star (f : Bool → m.R.Word) (A : F) :
    printed f (star A) = lifted (printed f A) := by
  simp only [printed,star,lifted,liftPattern,print,print_embed]

end
end SIT.Sharp.Recast.Binary
