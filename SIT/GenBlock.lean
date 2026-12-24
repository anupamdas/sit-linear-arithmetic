import SIT.AuxGen
import SIT.NodeRead
import SIT.NameProof

/-!
# Printing the generalization template at the actual table entries

The name certificate is precisely the one used by the binary name
construction. The child premise and conclusion are the literal lifted
words of the ordinary checker.
-/
namespace SIT.AuxGen
open Form Semantics Scan Stable
open Param (Model)
open Arithmetic (base)
open OrdinaryH (checker labels)
open UniformB (provAt)
open NameTemplates (certified prev print_wrap)
open NameDescriptions (headers)
open WordReplay (liftWord Good Emits Available)
open Scan.Grammar (counts)
open NodeLayout (layout)

variable {m : Model} {C D E : Nat} {q a b x y : m.R.Word} {W : List Nat} {z : Bool}

private theorem allImp (m : Model) : m.R.word [.all,.v,.imp] =
    m.R.word [.all] ⋄ m.R.word (Words.varWord 0) ⋄ m.R.word [.imp] :=
  (m.R.word_append m.ind [.all] [.v,.imp]).trans
    (congrArg (join (m.R.word [.all])) (m.R.word_append m.ind [.v] [.imp]))

theorem print_star (f : Bool → m.R.Word) (A : F) :
    print f (star A) = liftWord checker (print f A) := by
  simp only [star,print,print_embed,liftWord,allImp,assoc]

noncomputable def combine (W : List Nat) (x y : m.R.Word) :=
  m.R.word ((layout W).header .all) ⋄ m.R.word ((layout W).pre .all 1) ⋄ x ⋄
    m.R.word ((layout W).pre .all 0) ⋄ y

theorem print_body (W : List Nat) (f : Bool → m.R.Word) :
    print f (body W) = combine W (print f (prev W false)) (print f (prev W true)) := by
  rw [body,print_wrap]
  have negAll : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
    m.R.word_append m.ind [.neg] [.all]
  have negImp : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
    m.R.word_append m.ind [.neg] [.imp]
  have hp : pass W 0 false 2 = all 0 (imp (Form.eq 0 2) (prev W false)) := rfl
  have hr : pass W 0 true 3 = all 0 (imp (Form.eq 0 3) (prev W true)) := rfl
  have hd : (layout W).header .all = headers W ++ NodeLayout.binder 2 ++
      (NodeLayout.binder 3 ++ [.neg,.imp] ++ Words.word (Aux.ctor .all) ++ [.neg]) := rfl
  have h₁ : (layout W).pre .all 1 = [.neg,.imp] ++ [.all,.v,.imp] ++
      Words.word (Form.eq 0 2) := rfl
  have h₂ : (layout W).pre .all 0 = [.neg] ++ [.all,.v,.imp] ++
      Words.word (Form.eq 0 3) := rfl
  simp only [raw,ex,conj,subst,subst_embed,hp,hr,combine,hd,h₁,h₂,NodeLayout.binder,
    literal_append,negAll,negImp,allImp,assoc,print,print_embed,Form.eq,Words.word]

theorem combine_standard (m : Model) (W : List Nat) (A B : Fm) :
    combine W (m.R.word (Words.word A)) (m.R.word (Words.word B)) =
      m.R.word (Words.word (NodeLayout.binary W .all A B)) :=
  (NodeLayout.desc_binary m W .all rfl A B).symm

def Printed (W : List Nat) (d : m.R.Word) :=
  ∃ u : m.R.Word, counts.form m u ∧ m.M.le u.scale d.scale ∧
    d = m.R.word (headers W) ⋄ u

theorem emit (h : Rate C D E (prem W z) (star (body W))) (hq : Good (labels m) q)
    (hx : Printed W x) (hy : Printed W y)
    (sx : m.M.le x.scale (power m (ModelMark.weight m a) (C+1)))
    (sy : m.M.le y.scale (power m (ModelMark.weight m a) (C+1)))
    (name : Available (labels m) D q a (NameTemplates.line z x))
    (child : (m.R.stream m.ind).member q (liftWord checker y)) :
    Emits (labels m) E q a (liftWord checker (combine W x y)) := by
  obtain ⟨u,hu,lu,eu⟩ := hx
  obtain ⟨v,hv,lv,ev⟩ := hy
  let f := fun i : Bool => if i then v else u
  have hf (i) : counts.form m (f i) := by cases i; exact hu; exact hv
  have hs (i) : m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1)) := by
    cases i
    · exact m.R.trans lu sx
    · exact m.R.trans lv sy
  have ex : print f (prev W false) = x := (print_wrap W f _).trans eu.symm
  have ey : print f (prev W true) = y := (print_wrap W f _).trans ev.symm
  rw [← ex,← ey,← print_body,← print_star]
  apply h hq hf hs
  intro B hb
  rcases List.mem_cons.mp hb with rfl | hb
  · rw [certified,NameTemplates.print_line,ex]
    exact name
  · cases List.mem_singleton.mp hb
    rw [print_star,ey]
    exact Available.earlier child _ _

/-- One set of template variables and one exponent work for both
values of the flag in the name certificate. -/
theorem uniform :
    ∃ xs : List Nat, ∀ W, (∀ i ∈ xs, i ≠ 0 → i ∈ W) →
    ∀ C D, ∃ E, ∀ z, Rate C D E (prem W z) (star (body W)) := by
  obtain ⟨xs,hx⟩ := rate false
  obtain ⟨ys,hy⟩ := rate true
  refine ⟨xs ++ ys,?_⟩
  intro W hw C D
  obtain ⟨i,hi⟩ := hx W (fun j hj => hw j (List.mem_append_left _ hj)) C D
  obtain ⟨j,hj⟩ := hy W (fun l hl => hw l (List.mem_append_right _ hl)) C D
  refine ⟨i+j,?_⟩
  intro z m q a f hq hf hs hp
  cases z
  · exact (hi hq hf hs hp).raise (Nat.le_add_right _ _)
  · exact (hj hq hf hs hp).raise (Nat.le_add_left _ _)

end SIT.AuxGen
