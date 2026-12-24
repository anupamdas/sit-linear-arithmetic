import SIT.FragCalcAtom
import SIT.FragNodeRead

/-! # Printing the three atomic frame shapes, with one copy per name -/
namespace SIT.FragNode.Atomic
open Form Words Pass FragScan FragScan.Grammar FragTable
open FragPositive
open FragName.Templates (headers)
noncomputable section

variable {m : Model} {d : Tok} {W : List Nat} {i : Nat}

def combine (W : List Nat) (d : Tok) (z : J → m.R.Word) :=
  let pre := fun j => m.R.word ((layout W).pre d j)
  m.R.word ((layout W).header d) ⋄
    match (slots d).length with
    | 1 => pre 0 ⋄ z 0
    | 2 => pre 1 ⋄ z 0 ⋄ pre 0 ⋄ z 1
    | _ => pre 2 ⋄ z 0 ⋄ pre 1 ⋄ z 1 ⋄ pre 0 ⋄ z 2

variable {D : Type} {R : FragBuss.Ops D} (H : R.Models i) (hi : 1 ≤ i)
local notation "M" => words H hi
local notation "B" => Names.bundle H hi
local notation "hp" => Names.hp hi
open FragModal.Model (print print_embed literal_append)

theorem print_prefix (W : List Nat) (f : J → H.ring.Word) (A : F) :
    print (m := B) hp f ((fol J).prefix W A) =
      FragName.Templates.wrap (m := B) hp W (print (m := B) hp f A) := by
  open FragModal.Model in
    unfold FragName.Templates.wrap
    induction W with
    | nil =>
      exact (((M).stream).leftId _).symm
    | cons j js ih =>
      change print (m := B) hp f (.all j ((fol J).prefix js A)) = _
      rw [print,ih,headers,literal_cons hp .all (varWord j ++ headers js),
        literal_append hp,FragWord.Word.cat_assoc,FragWord.Word.cat_assoc]

theorem body_word (hlen : (slots d).length = 1 ∨ (slots d).length = 2 ∨ (slots d).length = 3) (W : List Nat) (f : J → H.ring.Word) :
    print (m := B) hp f (wrapped W d) =
      combine (m := M) W d (fun j => FragName.Templates.wrap (m := B) hp W (f j)) := by
  have av : (M).R.word [.all,.v,.imp] =
      (M).R.word [.all] ⋄ (M).R.word (varWord 0) ⋄ (M).R.word [.imp] :=
    (FragWord.word_append H.ring (M).ind.laws [.all] [.v,.imp]).trans
      (congrArg (FragWord.Word.cat (M).ind ((M).R.word [.all]))
        (FragWord.word_append H.ring (M).ind.laws [.v] [.imp]))
  have na : (M).R.word [.neg,.all] = (M).R.word [.neg] ⋄ (M).R.word [.all] :=
    FragWord.word_append H.ring (M).ind.laws [.neg] [.all]
  have ni : (M).R.word [.neg,.imp] = (M).R.word [.neg] ⋄ (M).R.word [.imp] :=
    FragWord.word_append H.ring (M).ind.laws [.neg] [.imp]
  have hl : pass W 0 (0 : J) 2 = all 0 (imp (Form.eq 0 2) (prev W 0)) := rfl
  have hr : pass W 0 (1 : J) 3 = all 0 (imp (Form.eq 0 3) (prev W 1)) := rfl
  have ht : pass W 0 (2 : J) 4 = all 0 (imp (Form.eq 0 4) (prev W 2)) := rfl
  have ew (x y : (M).R.Word) : FragWord.Word.cat ((B).weak hp).laws x y = x ⋄ y := rfl
  rw [wrapped,print_prefix H hi]
  rcases hlen with h|h|h
  · have hd : (layout W).header d = headers W ++ binder 2 ++
      ([.neg,.imp] ++ word (ctor1 d).body ++ [.neg]) := by
      change header W d = _
      rw [header,h]
    have p0 : (layout W).pre d 0 = [.all,.v,.imp] ++ word (Form.eq 0 2) := by
      change pre d 0 = _
      rw [pre,h]
      rfl
    simp only [raw,h,ex,conj,subst,subst_embed,hl,hr,ht,combine,hd,p0,binder,
      FragMatrixScan.append_eq,na,ni,av,assoc,FragWord.Word.cat_assoc,print,print_embed,
      Form.eq,Words.word,prev,print_prefix H hi,FragName.Templates.wrap,ew]
    rfl
  · have hd : (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ [.neg,.imp] ++ word (ctor d).body ++ [.neg]) := by
      change header W d = _
      rw [header,h]
    have p0 : (layout W).pre d 1 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
      change pre d 1 = _
      rw [pre,h]
      rfl
    have p1 : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
      change pre d 0 = _
      rw [pre,h]
      rfl
    simp only [raw,h,ex,conj,subst,subst_embed,hl,hr,ht,combine,hd,p0,p1,binder,
      FragMatrixScan.append_eq,na,ni,av,assoc,FragWord.Word.cat_assoc,print,print_embed,
      Form.eq,Words.word,prev,print_prefix H hi,FragName.Templates.wrap,ew]
    rfl
  · have hd : (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ binder 4 ++ [.neg,.imp] ++ word (ctor3 d).body ++ [.neg]) := by
      change header W d = _
      rw [header,h]
    have p0 : (layout W).pre d 2 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
      change pre d 2 = _
      rw [pre,h]
      rfl
    have p1 : (layout W).pre d 1 = [.neg] ++ [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
      change pre d 1 = _
      rw [pre,h]
      rfl
    have p2 : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 4) := by
      change pre d 0 = _
      rw [pre,h]
      rfl
    simp only [raw,h,ex,conj,subst,subst_embed,hl,hr,ht,combine,hd,p0,p1,p2,binder,
      FragMatrixScan.append_eq,na,ni,av,assoc,FragWord.Word.cat_assoc,print,print_embed,
      Form.eq,Words.word,prev,print_prefix H hi,FragName.Templates.wrap,ew]
    rfl

end
end SIT.FragNode.Atomic
