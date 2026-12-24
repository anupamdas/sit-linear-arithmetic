import SIT.BalanceNames
import SIT.MatrixScan

/-!
# Sorted prefix trees on arbitrary words

A formula is an arity tree with a formula constructor at its root.
At every contiguous subtree with such a root we check the argument
sorts. A variable argument must pass the actual unary name test.
A formula argument must be an arity tree starting with a formula tag.
This is a local test, with no recursion on a model word.
-/
namespace SIT.Scan
open Semantics.RingOps Words
open Param (Model)
variable {m : Model} {x y z u v p q : m.R.Word} {W : Weight m}

def Inside (x y : m.R.Word) := ∃ p q, y = p ⋄ x ⋄ q

theorem Inside.refl (x : m.R.Word) : Inside x x :=
  ⟨(m.R.stream m.ind).empty,(m.R.stream m.ind).empty,by rw [leftId,rightId]⟩

theorem Inside.le (h : Inside x y) : m.M.le x.scale y.scale := by
  obtain ⟨p,q,rfl⟩ := h
  exact m.R.trans (Word.left_le_cat_scale m.ind x q) (Word.right_le_cat_scale m.ind _ _)

theorem Inside.left (x y : m.R.Word) : Inside x (x ⋄ y) :=
  ⟨(m.R.stream m.ind).empty,y,(leftId _).symm⟩

theorem Inside.right (x y : m.R.Word) : Inside y (x ⋄ y) :=
  ⟨x,(m.R.stream m.ind).empty,by rw [rightId]⟩

theorem Inside.trans (h : Inside x y) (g : Inside y z) : Inside x z := by
  obtain ⟨p,q,rfl⟩ := h
  obtain ⟨u,v,rfl⟩ := g
  exact ⟨u ⋄ p,q ⋄ v,by simp only [assoc]⟩

namespace Grammar
def formTags : List Tok := [.eq,.zero,.succ,.add,.mul,.le,.imp,.neg,.iff,.all,.bd]

def slots : Tok → List Bool
  | .eq | .succ | .le => [false,false]
  | .add | .mul => [false,false,false]
  | .zero => [false]
  | .imp | .iff => [true,true]
  | .neg => [true]
  | .all => [false,true]
  | .bd => [false,false,true]
  | _ => []

def Head (x : m.R.Word) := ∃ d ∈ formTags, ∃ u, x = m.R.word [d] ⋄ u

def Args (P : m.R.Word → Prop) : List Bool → m.R.Word → Prop
  | [], x => x = (m.R.stream m.ind).empty
  | b :: bs, x => ∃ a u, x = a ⋄ u ∧ (if b then P a else a.isName) ∧ Args P bs u

def Shape (P : m.R.Word → Prop) (x : m.R.Word) :=
  ∃ d ∈ formTags, ∃ u, x = m.R.word [d] ⋄ u ∧ Args P (slots d) u

namespace Tallies
variable (T : Tallies)

def candidate (m : Model) (x : m.R.Word) := (T.weight m).Tree x ∧ Head x

def safe (m : Model) (x : m.R.Word) :=
  ∀ y, Inside y x → T.candidate m y → Shape (T.candidate m) y

def form (m : Model) (x : m.R.Word) := T.candidate m x ∧ T.safe m x

end Tallies
end Grammar
end SIT.Scan

namespace SIT.Scan
open Semantics.RingOps Words
open Param (Model)
variable {m : Model} {x y z u v p q : m.R.Word} {W : Weight m}

theorem Weight.Tree.suffix_drop (h : W.Tree (p ⋄ u)) (ne : u ≠ (m.R.stream m.ind).empty) :
    m.R.LT (W.pos u) (W.neg u) := by
  have le := h.before_le ⟨u,rfl⟩ (fun e => ne
    ((m.R.stream m.ind).leftCancel (e.symm.trans (rightId p).symm)))
  obtain ⟨hp,hu⟩ := Weight.clean_parts h.clean
  have lt := h.drop
  rw [W.pos_cat hp hu,W.neg_cat hp hu] at lt
  exact fun ge => lt (m.R.mul_le_mul le ge)

/-- A complete subtree cannot cross the right boundary of an earlier
complete tree. This uses the balance of its nonempty suffix. -/
theorem Inside.separate (h : Inside z (x ⋄ y)) (hx : W.Tree x) (hz : W.Tree z) :
    Inside z x ∨ Inside z y := by
  obtain ⟨p,q,e⟩ := h
  rcases (m.R.stream m.ind).compare e with ⟨u,_,hu⟩ | ⟨u,he,hu⟩
  · exact .inr ⟨u,q,hu⟩
  change x = p ⋄ u at he
  change z ⋄ q = u ⋄ y at hu
  by_cases h0 : u = (m.R.stream m.ind).empty
  · rw [h0,leftId] at hu
    exact .inr ⟨_,q,hu.symm.trans (leftId _).symm⟩
  left
  subst x
  rcases (m.R.stream m.ind).compare hu with ⟨v,rfl,_⟩ | ⟨v,ev,_⟩
  · exact ⟨p,v,rfl⟩
  have eq : u = z := by
    apply Classical.byContradiction
    intro ne
    exact hx.suffix_drop h0 (hz.before_le ⟨v,ev⟩ ne)
  rw [eq]
  exact Inside.right p z

theorem Inside.below_tag {d : Tok} (h : Inside z (m.R.word [d] ⋄ x))
    (hx : W.Tree (m.R.word [d] ⋄ x)) (hz : W.Tree z) :
    z = m.R.word [d] ⋄ x ∨ Inside z x := by
  obtain ⟨p,q,e⟩ := h
  by_cases ep : p = (m.R.stream m.ind).empty
  · rw [ep,leftId] at e
    exact .inl (hz.unique hx ⟨q,e⟩)
  obtain ⟨u,_,hu⟩ := MatrixScan.token_left e.symm ep
  exact .inr ⟨u,q,hu⟩

namespace Grammar

theorem no_head_in_name (hx : x.isName) (h : Inside y x) (hy : Head y) : False := by
  obtain ⟨p,q,rfl⟩ := h
  obtain ⟨d,hd,u,rfl⟩ := hy
  have e := MatrixScan.token_in_name hx (d := d) (p := p) (r := u ⋄ q) (by rw [assoc])
  rcases e with rfl|rfl <;> simp [formTags] at hd

variable {P Q : m.R.Word → Prop} {bs : List Bool}

theorem Args.map (h : Args P bs x) (f : ∀ a, Inside a x → P a → Q a) :
    Args Q bs x := by
  induction bs generalizing x with
  | nil => exact h
  | cons b bs ih =>
    obtain ⟨a,u,rfl,ha,hu⟩ := h
    refine ⟨a,u,rfl,?_,ih hu (fun c hc => f c (hc.trans (Inside.right _ _)))⟩
    cases b
    · exact ha
    · exact f a (Inside.left _ _) ha

theorem Shape.map (h : Shape P x) (f : ∀ a, Inside a x → P a → Q a) :
    Shape Q x := by
  obtain ⟨d,hd,u,rfl,hu⟩ := h
  exact ⟨d,hd,u,rfl,hu.map (fun c hc => f c (hc.trans (Inside.right _ _)))⟩

namespace Tallies
variable {T : Tallies}

theorem safe.inside (h : T.safe m x) (e : Inside y x) : T.safe m y :=
  fun _ i => h _ (i.trans e)

theorem safe.name (T : Tallies) (hx : x.isName) : T.safe m x :=
  fun _ i hy => False.elim (no_head_in_name hx i hy.2)

theorem safe.join (hx : T.safe m x) (hy : T.safe m y) (ht : (T.weight m).Tree x) :
    T.safe m (x ⋄ y) := by
  intro z h hz
  rcases h.separate ht hz.1 with h|h
  · exact hx _ h hz
  · exact hy _ h hz

theorem form.out (hx : T.form m x) : Shape (T.form m) x :=
  (hx.2 x (Inside.refl x) hx.1).map (fun _ i h => ⟨h,hx.2.inside i⟩)

theorem args_sound (h : Args (T.form m) bs x) :
    (T.weight m).Forest x bs.length ∧ T.safe m x := by
  induction bs generalizing x with
  | nil =>
    cases (show x = _ from h)
    refine ⟨Weight.forest_empty _,?_⟩
    rintro y ⟨p,q,e⟩ hy
    have empty := (m.R.stream m.ind).unit e.symm
    exact False.elim (hy.1.ne ((m.R.stream m.ind).unit empty.2).1)
  | cons b bs ih =>
    obtain ⟨a,u,rfl,ha,gu⟩ := h
    obtain ⟨hu,su⟩ := ih gu
    have step : (T.weight m).Tree a ∧ T.safe m a := by
      cases b
      · exact ⟨T.name_tree ha,safe.name T ha⟩
      · exact ⟨ha.1.1,ha.2⟩
    rw [List.length_cons,Nat.add_comm]
    exact ⟨step.1.append hu,step.2.join su step.1⟩

theorem form_iff : T.form m x ↔ Shape (T.form m) x := by
  refine ⟨form.out,?_⟩
  rintro ⟨d,hd,u,rfl,hu⟩
  have ne : d ≠ .sep := by rintro rfl; simp [formTags] at hd
  have len : (slots d).length = Balance.arity d := by
    cases d <;> simp [formTags,slots,Balance.arity] at hd ⊢
  obtain ⟨ht,su⟩ := args_sound hu
  rw [len] at ht
  have tree := (T.arity d ne).node ht
  refine ⟨⟨tree,d,hd,u,rfl⟩,?_⟩
  intro y h hy
  rcases h.below_tag tree hy.1 with rfl | h'
  · exact ⟨d,hd,u,rfl,hu.map (fun _ _ hc => hc.1)⟩
  · exact su y h' hy

theorem tag_form_iff (d : Tok) (h : d ∈ formTags) :
    T.form m (m.R.word [d] ⋄ x) ↔ Args (T.form m) (slots d) x := by
  rw [form_iff]
  refine ⟨?_,fun hx => ⟨d,h,x,rfl,hx⟩⟩
  rintro ⟨e,_,v,he,hv⟩
  obtain ⟨hd,rfl⟩ := Word.same_cut m.ind he rfl
  cases (List.cons.inj (m.R.word_inj hd)).1
  exact hv

theorem form.prefix (h : T.form m x) (g : T.form m y) (e : x ⋄ u = y ⋄ v) :
    x = y ∧ u = v := h.1.1.prefix g.1.1 e

end Tallies
end Grammar
end SIT.Scan
