import Bridge.BindInfo
import Bridge.BuildExact

/-! # Fixed subformulas inside a fully inspected guard

The ordinary fixed-term proof works with a mark on every descendant
instead of a depth reservation in the original printed line. -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
open FragLengthGraph Grammar Words Build
noncomputable section
variable {m : World} {z b r : m.D} {d : Nat} {p : m.R.Word}
    {S : Map m} (W : List Nat) (g : Budget.Block m.h (m.O.len z) b r)

omit [View] in
private theorem token (d : Tok) (u : List Tok) :
    m.R.word (d :: u) = m.R.word [d] ⋄ m.R.word u :=
  FragWord.word_append m.R m.ind [d] u

include g
variable (unfoldingRule : ∀ a v, S a v →
    Build.body (Node.layout W) (Names.Graph W m z b r) S (Mark.marked lengthF p d) a v)
include unfoldingRule

theorem exact_full (A : Fm)
    (here : Full p d (m.R.word (word A))) :
    ∀ v, S (m.R.word (word A)) v → v = m.R.word (word (Node.desc W A)) := by
  induction A with
  | hole i => cases i
  | atom a =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.atom a))) :=
      here.head
    exact exact_atom W g a (((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2)
  | imp a b ha hb =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.imp a b))) :=
      here.head
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,FragWord.word_append m.R m.ind] at here h
    have child := Mark.imp_child (tallies.form_word (m := m) a) (tallies.form_word b)
    rw [Node.desc]
    exact fixed_binary rfl
      (FixedArg.formula a (ha (here.next (child false))))
      (FixedArg.formula b (hb (here.next (child true)))) h
  | iff a b ha hb =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.iff a b))) :=
      here.head
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,FragWord.word_append m.R m.ind] at here h
    have child := Mark.iff_child (tallies.form_word (m := m) a) (tallies.form_word b)
    rw [Node.desc]
    exact fixed_binary rfl
      (FixedArg.formula a (ha (here.next (child false))))
      (FixedArg.formula b (hb (here.next (child true)))) h
  | neg a ha =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.neg a))) :=
      here.head
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token] at here h
    have child := Mark.neg_child (tallies.form_word (m := m) a)
    rw [Node.desc]
    exact fixed_unary rfl
      (FixedArg.formula a (ha (here.next child))) h
  | all i a ha =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.all i a))) :=
      here.head
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,FragWord.word_append m.R m.ind] at here h
    have child := Mark.all_child (FragWord.Word.var_name m.ind m.R i) (tallies.form_word a)
    rw [Node.desc]
    exact fixed_binary rfl (FixedArg.name W g i)
      (FixedArg.formula a (ha (here.next child))) h
  | bd i j a ha =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.bd i j a))) :=
      here.head
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,List.append_assoc,FragWord.word_append m.R m.ind,
      FragWord.word_append m.R m.ind] at here h
    have child := Mark.bd_child (FragWord.Word.var_name m.ind m.R i)
      (FragWord.Word.var_name m.ind m.R j) (tallies.form_word a)
    rw [Node.desc]
    exact fixed_ternary rfl (FixedArg.name W g i) (FixedArg.name W g j)
      (FixedArg.formula a (ha (here.next child))) h

end
end SIT.Sharp.Recast.Node.Bind
