import Bridge.ExactNode

/-!
# Exact description of the final standard formula

Induction here is on a standard formula. Each strictly positive descent
along a marked source line consumes one unit of the fixed depth budget.
Neither the line's position nor the surrounding proof word is standard.
-/
namespace SIT.Sharp.Recast.Build
variable [View]
open FragLengthGraph Grammar Words
noncomputable section
variable {m : World} {z b r : m.D} {d : Nat} {p v : m.R.Word}
    {S : Map m} (W : List Nat) (g : Budget.Block m.h (m.O.len z) b r)

omit [View] in
private theorem token (d : Tok) (u : List Tok) :
    m.R.word (d :: u) = m.R.word [d] ⋄ m.R.word u :=
  FragWord.word_append m.R m.ind [d] u

include g

theorem exact_atom (a : Atom)
    (read : node (Node.layout W) (Names.Graph W m z b r) S
      (m.R.word (atomWord a)) v) :
    v = m.R.word (word (Node.desc W (.atom a))) := by
  have arg := FixedArg.name (T := S) W g
  cases a with
  | zero i =>
    rw [atomWord,token] at read
    rw [Node.desc]
    exact fixed_unary rfl (arg i) read
  | eq i j =>
    rw [atomWord,token,FragWord.word_append m.R m.ind] at read
    rw [Node.desc]
    exact fixed_binary rfl (arg i) (arg j) read
  | succ i j =>
    rw [atomWord,token,FragWord.word_append m.R m.ind] at read
    rw [Node.desc]
    exact fixed_binary rfl (arg i) (arg j) read
  | le i j =>
    rw [atomWord,token,FragWord.word_append m.R m.ind] at read
    rw [Node.desc]
    exact fixed_binary rfl (arg i) (arg j) read
  | add i j k =>
    rw [atomWord,token,List.append_assoc,FragWord.word_append m.R m.ind,
      FragWord.word_append m.R m.ind] at read
    rw [Node.desc]
    exact fixed_ternary rfl (arg i) (arg j) (arg k) read
  | mul i j k =>
    rw [atomWord,token,List.append_assoc,FragWord.word_append m.R m.ind,
      FragWord.word_append m.R m.ind] at read
    rw [Node.desc]
    exact fixed_ternary rfl (arg i) (arg j) (arg k) read

variable (unfoldingRule : ∀ a v, S a v →
    body (Node.layout W) (Names.Graph W m z b r) S (Mark.marked lengthF p d) a v)
include unfoldingRule

theorem exact_at (A : Fm) {e : Nat} (depth : e + A.len ≤ d)
    (here : Mark.base p e (m.R.word (word A))) :
    ∀ v, S (m.R.word (word A)) v → v = m.R.word (word (Node.desc W A)) := by
  induction A generalizing e with
  | hole i => cases i
  | atom a =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.atom a))) :=
      Or.inl (Mark.base_more here (by omega))
    exact exact_atom W g a (((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2)
  | imp a b ha hb =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.imp a b))) :=
      Or.inl (Mark.base_more here (by omega))
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,FragWord.word_append m.R m.ind] at here h
    rw [Form.len] at depth
    have child := Mark.imp_child (tallies.form_word (m := m) a) (tallies.form_word b)
    rw [Node.desc]
    exact fixed_binary rfl
      (FixedArg.formula a (ha (e := e+1) (by omega) (Mark.base_child here (child false))))
      (FixedArg.formula b (hb (e := e+1) (by omega) (Mark.base_child here (child true)))) h
  | iff a b ha hb =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.iff a b))) :=
      Or.inl (Mark.base_more here (by omega))
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,FragWord.word_append m.R m.ind] at here h
    rw [Form.len] at depth
    have child := Mark.iff_child (tallies.form_word (m := m) a) (tallies.form_word b)
    rw [Node.desc]
    exact fixed_binary rfl
      (FixedArg.formula a (ha (e := e+1) (by omega) (Mark.base_child here (child false))))
      (FixedArg.formula b (hb (e := e+1) (by omega) (Mark.base_child here (child true)))) h
  | neg a ha =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.neg a))) :=
      Or.inl (Mark.base_more here (by omega))
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token] at here h
    rw [Form.len] at depth
    have child := Mark.neg_child (tallies.form_word (m := m) a)
    rw [Node.desc]
    exact fixed_unary rfl
      (FixedArg.formula a (ha (e := e+1) (by omega) (Mark.base_child here child))) h
  | all i a ha =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.all i a))) :=
      Or.inl (Mark.base_more here (by omega))
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,FragWord.word_append m.R m.ind] at here h
    rw [Form.len] at depth
    have child := Mark.all_child (FragWord.Word.var_name m.ind m.R i) (tallies.form_word a)
    rw [Node.desc]
    exact fixed_binary rfl (FixedArg.name W g i)
      (FixedArg.formula a (ha (e := e+1) (by omega) (Mark.base_child here child))) h
  | bd i j a ha =>
    intro v read
    have marked : Mark.marked lengthF p d (m.R.word (word (.bd i j a))) :=
      Or.inl (Mark.base_more here (by omega))
    have h := ((unfoldingRule _ _ read).resolve_right (fun h => h.1 marked)).2
    rw [word,token,List.append_assoc,FragWord.word_append m.R m.ind,
      FragWord.word_append m.R m.ind] at here h
    rw [Form.len] at depth
    have child := Mark.bd_child (FragWord.Word.var_name m.ind m.R i)
      (FragWord.Word.var_name m.ind m.R j) (tallies.form_word a)
    rw [Node.desc]
    exact fixed_ternary rfl (FixedArg.name W g i) (FixedArg.name W g j)
      (FixedArg.formula a (ha (e := e+1) (by omega) (Mark.base_child here child))) h

theorem exact_standard (A : Fm) (depth : A.len ≤ d)
    (printed : m.stream.member p (m.R.word (word A))) (read : S (m.R.word (word A)) v) :
    v = m.R.word (word (Node.desc W A)) :=
  exact_at W g unfoldingRule A (by rw [Nat.zero_add]; exact depth) (Mark.root 0 printed) v read

end
end SIT.Sharp.Recast.Build
