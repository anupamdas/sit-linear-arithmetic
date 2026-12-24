import SIT.FragModalBinary
import SIT.FragNodeLayout

/-!
# Literal interpretation of binary replay templates

Both arguments on the right of the printing equation are the already
wrapped entries of the description table. Neither is duplicated.
-/
namespace SIT.FragPositive.Binary
open Semantics Form FragNode FragModal FragModal.Model FragModal.Replay
open FragName.Templates (print_wrap prev certified)
open FragScan.Grammar (slots)
open FragCheck.Pattern FragCheck.Pattern.Printed
noncomputable section
variable {T : Theory} {m : Model T} (hp : T.Positive)
local infixr:70 " ⋄ " => FragWord.Word.cat (m.weak hp)

def combine (W : List Nat) (d : Words.Tok) (x y : m.R.Word) :=
  m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 1) ⋄ x ⋄
    m.R.word ((layout W).pre d 0) ⋄ y

theorem print_body (W : List Nat) (d : Words.Tok) (h : (slots d).length = 2)
    (f : Bool → m.R.Word) :
    print hp f (wrapped W d) =
      combine hp W d (print hp f (prev W false)) (print hp f (prev W true)) := by
  rw [wrapped,print_wrap hp]
  have av : m.R.word [.all,.v,.imp] =
      m.R.word [.all] ⋄ m.R.word (Words.varWord 0) ⋄ m.R.word [.imp] :=
    (FragWord.word_append m.R (m.weak hp) [.all] [.v,.imp]).trans
      (congrArg (FragWord.Word.cat (m.weak hp) (m.R.word [.all]))
        (FragWord.word_append m.R (m.weak hp) [.v] [.imp]))
  have na : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    FragWord.word_append m.R (m.weak hp) [.neg] [.all]
  have ni : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
    FragWord.word_append m.R (m.weak hp) [.neg] [.imp]
  have hl : pass W 0 false 2 = all 0 (imp (Form.eq 0 2) (prev W false)) := rfl
  have hr : pass W 0 true 3 = all 0 (imp (Form.eq 0 3) (prev W true)) := rfl
  have hd : (layout W).header d = FragName.Templates.headers W ++ binder 2 ++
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
  simp only [raw,ex,conj,subst,subst_embed,hl,hr,combine,hd,h₁,h₂,binder,
    literal_append hp.hasWords,na,ni,av,FragWord.Word.cat_assoc,print,print_embed,Form.eq,Words.word,
    FragName.Templates.wrap]

def lifted (i : Nat) (x : m.R.Word) :=
  print hp (fun _ : Unit => x) (liftPattern (checker i))

theorem print_star (i : Nat) (f : Bool → m.R.Word) (A : F) :
    print hp f (star i A) = lifted hp i (print hp f A) := by
  simp only [star,lifted,liftPattern,print,print_embed]

def Printed (g : Syntax m) (W : List Nat) (x : m.R.Word) :=
  ∃ a : m.R.Word, g.form a ∧ (m.stream hp).clean a ∧ m.M.le a.scale x.scale ∧
    x = FragName.Templates.wrap hp W a

theorem printed_wrap {g : Syntax m} (W : List Nat) {x : m.R.Word}
    (h : FragName.Templates.Ok hp g x) :
    Printed hp g W (FragName.Templates.wrap hp W x) :=
  ⟨x,h.1,h.2,FragWord.Word.right_le_cat_scale (m.weak hp) _ _,rfl⟩

end
end SIT.FragPositive.Binary
