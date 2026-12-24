import SIT.FragTypedTree

/-!
# Uniform introduction for sorted formula words

The constructor rules apply to arbitrary model words. Only their
application to fixed literal formulas uses induction over Lean syntax.
-/

namespace SIT.FragScan.Grammar

open FragTable (Model)
open Semantics.RingOps Words

variable {m : Model} {a b c : m.R.Word} {P : m.R.Word → Prop}
    {i j k : Bool}

theorem Args.single (h : if i then P a else a.isName) : Args P [i] a :=
  ⟨a,_,(rightId a).symm,h,rfl⟩

theorem Args.pair (ha : if i then P a else a.isName) (hb : if j then P b else b.isName) :
    Args P [i,j] (a ⋄ b) := ⟨a,b,rfl,ha,Args.single hb⟩

theorem Args.triple (ha : if i then P a else a.isName) (hb : if j then P b else b.isName)
    (hc : if k then P c else c.isName) :
    Args P [i,j,k] (a ⋄ b ⋄ c) := ⟨a,_,rfl,ha,Args.pair hb hc⟩

namespace Tallies
variable (T : Tallies)

theorem form_zero (ha : a.isName) : T.form m (m.R.word [.zero] ⋄ a) :=
  (tag_form_iff .zero (by decide)).mpr (Args.single (i := false) ha)

theorem form_eq (ha : a.isName) (hb : b.isName) : T.form m (m.R.word [.eq] ⋄ a ⋄ b) :=
  (tag_form_iff .eq (by decide)).mpr (Args.pair (i := false) (j := false) ha hb)

theorem form_succ (ha : a.isName) (hb : b.isName) : T.form m (m.R.word [.succ] ⋄ a ⋄ b) :=
  (tag_form_iff .succ (by decide)).mpr (Args.pair (i := false) (j := false) ha hb)

theorem form_le (ha : a.isName) (hb : b.isName) : T.form m (m.R.word [.le] ⋄ a ⋄ b) :=
  (tag_form_iff .le (by decide)).mpr (Args.pair (i := false) (j := false) ha hb)

theorem form_add (ha : a.isName) (hb : b.isName) (hc : c.isName) :
    T.form m (m.R.word [.add] ⋄ a ⋄ b ⋄ c) :=
  (tag_form_iff .add (by decide)).mpr
    (Args.triple (i := false) (j := false) (k := false) ha hb hc)

theorem form_mul (ha : a.isName) (hb : b.isName) (hc : c.isName) :
    T.form m (m.R.word [.mul] ⋄ a ⋄ b ⋄ c) :=
  (tag_form_iff .mul (by decide)).mpr
    (Args.triple (i := false) (j := false) (k := false) ha hb hc)

theorem form_neg (ha : T.form m a) : T.form m (m.R.word [.neg] ⋄ a) :=
  (tag_form_iff .neg (by decide)).mpr (Args.single (i := true) ha)

theorem form_imp (ha : T.form m a) (hb : T.form m b) :
    T.form m (m.R.word [.imp] ⋄ a ⋄ b) :=
  (tag_form_iff .imp (by decide)).mpr (Args.pair (i := true) (j := true) ha hb)

theorem form_iff_tag (ha : T.form m a) (hb : T.form m b) :
    T.form m (m.R.word [.iff] ⋄ a ⋄ b) :=
  (tag_form_iff .iff (by decide)).mpr (Args.pair (i := true) (j := true) ha hb)

theorem form_all (ha : a.isName) (hb : T.form m b) :
    T.form m (m.R.word [.all] ⋄ a ⋄ b) :=
  (tag_form_iff .all (by decide)).mpr (Args.pair (i := false) (j := true) ha hb)

theorem form_bd (ha : a.isName) (hb : b.isName) (hc : T.form m c) :
    T.form m (m.R.word [.bd] ⋄ a ⋄ b ⋄ c) :=
  (tag_form_iff .bd (by decide)).mpr
    (Args.triple (i := false) (j := false) (k := true) ha hb hc)

private theorem token (d : Tok) (u : List Tok) :
    m.R.word (d :: u) = m.R.word [d] ⋄ m.R.word u :=
  FragWord.word_append m.R m.ind [d] u

theorem form_atom (A : Atom) : T.form m (m.R.word (atomWord A)) := by
  have hn := FragWord.Word.var_name m.ind m.R
  cases A with
  | zero x =>
    rw [atomWord,token]
    exact T.form_zero (hn x)
  | eq x y =>
    rw [atomWord,token,FragWord.word_append m.R m.ind]
    exact T.form_eq (hn x) (hn y)
  | le x y =>
    rw [atomWord,token,FragWord.word_append m.R m.ind]
    exact T.form_le (hn x) (hn y)
  | succ x y =>
    rw [atomWord,token,FragWord.word_append m.R m.ind]
    exact T.form_succ (hn x) (hn y)
  | add x y z =>
    rw [atomWord,token,List.append_assoc,FragWord.word_append m.R m.ind,FragWord.word_append m.R m.ind]
    exact T.form_add (hn x) (hn y) (hn z)
  | mul x y z =>
    rw [atomWord,token,List.append_assoc,FragWord.word_append m.R m.ind,FragWord.word_append m.R m.ind]
    exact T.form_mul (hn x) (hn y) (hn z)

theorem form_word (A : Fm) : T.form m (m.R.word (Words.word A)) := by
  have hn := FragWord.Word.var_name m.ind m.R
  induction A with
  | atom a => exact T.form_atom a
  | hole i => cases i
  | imp _ _ h g =>
    rw [Words.word,token,FragWord.word_append m.R m.ind]
    exact T.form_imp h g
  | iff _ _ h g =>
    rw [Words.word,token,FragWord.word_append m.R m.ind]
    exact T.form_iff_tag h g
  | neg _ h =>
    rw [Words.word,token]
    exact T.form_neg h
  | all i _ h =>
    rw [Words.word,token,FragWord.word_append m.R m.ind]
    exact T.form_all (hn i) h
  | bd i j _ h =>
    rw [Words.word,token,List.append_assoc,FragWord.word_append m.R m.ind,FragWord.word_append m.R m.ind]
    exact T.form_bd (hn i) (hn j) h

end Tallies
end SIT.FragScan.Grammar
