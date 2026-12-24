import SIT.FragNodeRowInd
import SIT.FragModalBinaryPrint
import SIT.FragCalcNameNodes

/-!
# The raw formulas underlying all wrapped table values

The arity cases use only fixed arithmetic contexts and earlier rows.
The one induction over a nonstandard scale is `formed_induction`.
-/
namespace SIT.FragNode
open Semantics FragScan FragScan.Grammar Words FragNode.Layout
open FragTable (Model)
open FragName.Templates (headers)
noncomputable section

variable {m : Model} {r x y z w p a b : m.R.Word} {W : List Nat} {d : Tok}

def Wrapped (W : List Nat) (x : m.R.Word) :=
  ∃ b, tallies.form m b ∧ x = m.R.word (headers W) ⋄ b

theorem Wrapped.form (h : Wrapped W x) : tallies.form m x := by
  obtain ⟨b,f,rfl⟩ := h
  induction W with
  | nil => change tallies.form m (m.stream.empty ⋄ b); rw [leftId]; exact f
  | cons i is ih =>
    rw [headers,show m.R.word (.all :: (varWord i ++ headers is)) =
      m.R.word [.all] ⋄ m.R.word (varWord i ++ headers is) from
      FragWord.word_append m.R m.ind [.all] _,FragWord.word_append m.R m.ind,
      assoc,assoc]
    exact tallies.form_all (FragWord.Word.var_name m.ind m.R i) ih

private def Ex (j : Nat) (a : m.R.Word) :=
  m.R.word [.neg] ⋄ m.R.word [.all] ⋄ m.R.word (varWord j) ⋄ m.R.word [.neg] ⋄ a

private def AndW (a b : m.R.Word) :=
  m.R.word [.neg] ⋄ m.R.word [.imp] ⋄ a ⋄ m.R.word [.neg] ⋄ b

private def Arg (j : Nat) (a : m.R.Word) :=
  m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] ⋄ m.R.word (word (Form.eq 0 j)) ⋄ a

private theorem exForm (j : Nat) (f : tallies.form m x) : tallies.form m (Ex j x) :=
  tallies.form_neg (tallies.form_all (FragWord.Word.var_name m.ind m.R j) (tallies.form_neg f))

private theorem andForm (f : tallies.form m x) (g : tallies.form m y) :
    tallies.form m (AndW x y) :=
  tallies.form_neg (tallies.form_imp f (tallies.form_neg g))

private theorem argForm (j : Nat) (f : tallies.form m x) : tallies.form m (Arg j x) :=
  tallies.form_all (FragWord.Word.var_name m.ind m.R 0)
    (tallies.form_imp (tallies.form_word (Form.eq 0 j)) f)

private theorem na (m : Model) : m.R.word [.neg,.all] = m.R.word [.neg] ⋄ m.R.word [.all] :=
  FragWord.word_append m.R m.ind [.neg] [.all]
private theorem ni (m : Model) : m.R.word [.neg,.imp] = m.R.word [.neg] ⋄ m.R.word [.imp] :=
  FragWord.word_append m.R m.ind [.neg] [.imp]
private theorem av (m : Model) : m.R.word [.all,.v,.imp] =
    m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] :=
  (FragWord.word_append m.R m.ind [.all] [.v,.imp]).trans
    (congrArg (FragWord.Word.cat m.ind (m.R.word [.all]))
      (FragWord.word_append m.R m.ind [.v] [.imp]))

private theorem parts_one (h : (slots d).length = 1) (f : tallies.form m x) :
    Wrapped W (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 0) ⋄ x) := by
  have h0 : (layout W).pre d 0 = [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre d 0 = _
    rw [pre,h]
    rfl
  refine ⟨_,exForm 2 (andForm (tallies.form_word (ctor1 d).body) (argForm 2 f)),?_⟩
  rw [h0,show (layout W).header d = headers W ++ binder 2 ++
      ([.neg,.imp] ++ word (ctor1 d).body ++ [.neg]) by
        change header W d = _
        rw [header,h]]
  simp only [binder,FragWord.word_append m.R m.ind,na,ni,av,assoc,Ex,AndW,Arg]

private theorem parts_two (h : (slots d).length = 2) (f : tallies.form m x)
    (g : tallies.form m y) :
    Wrapped W (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 1) ⋄ x ⋄
      m.R.word ((layout W).pre d 0) ⋄ y) := by
  have h1 : (layout W).pre d 1 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre d 1 = _
    rw [pre,h]
    rfl
  have h0 : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
    change pre d 0 = _
    rw [pre,h]
    rfl
  refine ⟨_,exForm 2 (exForm 3 (andForm (tallies.form_word (ctor d).body)
    (andForm (argForm 2 f) (argForm 3 g)))),?_⟩
  rw [h1,h0,show (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ [.neg,.imp] ++ word (ctor d).body ++ [.neg]) by
        change header W d = _
        rw [header,h]]
  simp only [binder,FragWord.word_append m.R m.ind,na,ni,av,assoc,Ex,AndW,Arg]

private theorem parts_three (h : (slots d).length = 3) (f : tallies.form m x)
    (g : tallies.form m y) (k : tallies.form m z) :
    Wrapped W (m.R.word ((layout W).header d) ⋄ m.R.word ((layout W).pre d 2) ⋄ x ⋄
      m.R.word ((layout W).pre d 1) ⋄ y ⋄ m.R.word ((layout W).pre d 0) ⋄ z) := by
  have h2 : (layout W).pre d 2 = [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 2) := by
    change pre d 2 = _
    rw [pre,h]
    rfl
  have h1 : (layout W).pre d 1 = [.neg] ++ [.neg,.imp] ++ [.all,.v,.imp] ++ word (Form.eq 0 3) := by
    change pre d 1 = _
    rw [pre,h]
    rfl
  have h0 : (layout W).pre d 0 = [.neg] ++ [.all,.v,.imp] ++ word (Form.eq 0 4) := by
    change pre d 0 = _
    rw [pre,h]
    rfl
  refine ⟨_,exForm 2 (exForm 3 (exForm 4 (andForm (tallies.form_word (ctor3 d).body)
    (andForm (argForm 2 f) (andForm (argForm 3 g) (argForm 4 k)))))),?_⟩
  rw [h2,h1,h0,show (layout W).header d = headers W ++ binder 2 ++
      (binder 3 ++ binder 4 ++ [.neg,.imp] ++ word (ctor3 d).body ++ [.neg]) by
        change header W d = _
        rw [header,h]]
  simp only [binder,FragWord.word_append m.R m.ind,na,ni,av,assoc,Ex,AndW,Arg]

private theorem input_form_of {j : Bool}
    (h : input (Names.graph W m) r j a x) (hr : Formed m r) : tallies.form m x := by
  cases j
  · exact (Names.graph_out h).2.1
  · exact hr (input_form h).2

theorem node_wrapped (h : (layout W).node (Names.graph W m) r a b) (hr : Formed m r) :
    Wrapped W b := by
  obtain ⟨d,hd,x,y,_,rfl,g⟩ := h
  have cases' : (∃ j, slots d = [j]) ∨ (∃ j l, slots d = [j,l]) ∨
      (∃ j l k, slots d = [j,l,k]) := by
    cases d <;> simp_all [formTags,slots]
  rcases cases' with ⟨j,e⟩|⟨j,l,e⟩|⟨j,l,k,e⟩
  · rw [e] at g
    obtain ⟨u,hu,rfl⟩ := parts_single g
    exact parts_one (by rw [e];rfl) (input_form_of hu hr)
  · rw [e] at g
    obtain ⟨_,_,_,u,_,rfl,hu,g⟩ := g
    obtain ⟨v,hv,rfl⟩ := parts_single g
    exact parts_two (by rw [e];rfl) (input_form_of hu hr) (input_form_of hv hr)
  · rw [e] at g
    obtain ⟨_,_,_,u,_,rfl,hu,_,_,_,v,_,rfl,hv,g⟩ := g
    obtain ⟨w,hw,rfl⟩ := parts_single g
    exact parts_three (by rw [e];rfl) (input_form_of hu hr) (input_form_of hv hr)
      (input_form_of hw hr)

private theorem standard_wrap (W : List Nat) (A : Fm) :
    Wrapped W (m.R.word (word (FragName.Templates.wrapped W A))) := by
  rw [FragName.Templates.word_wrap,FragWord.word_append m.R m.ind]
  exact ⟨_,tallies.form_word _,rfl⟩

namespace Pass
variable {k : Nat} {n : m.D} {t : m.R.Word}
theorem row_wrapped (h : row W k m n p r a b) (hr : Formed m r) : Wrapped W b := by
  rcases h.1 with ⟨_,h⟩|⟨_,rfl⟩
  · exact node_wrapped h hr
  · change Wrapped W (m.R.word (word (binary W .eq (ref W 0) (ref W 0))))
    unfold binary
    apply standard_wrap

theorem table_formed (h : m.stream.checked (row W k m n p) t) : Formed m t :=
  formed_induction (fun r a b hr ih => (row_wrapped (h.2.2 r a b hr) ih).form)

theorem stored_wrap (h : m.stream.checked (row W k m n p) t) (l : m.stream.lookup t a b) :
    Wrapped W b := by
  obtain ⟨u,hu⟩ := l
  apply row_wrapped (h.2.2 u a b hu)
  rintro x y ⟨r,hr⟩
  apply table_formed h (a := x)
  obtain ⟨v,e⟩ := row_pref hu
  rw [e]
  exact ⟨r,m.stream.row_left hr⟩

end Pass

open FragPositive FragBuss Names

theorem Wrapped.printed {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
    {hi : 1 ≤ i} {x : H.ring.Word} (h : Wrapped W (m := words H hi) x) :
    Binary.Printed (hp hi) (grammar H hi) W x := by
  obtain ⟨b,hb,rfl⟩ := h
  exact Binary.printed_wrap _ _ ⟨hb,hb.1.1.clean⟩

end
end SIT.FragNode
