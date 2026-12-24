import SIT.BalanceNames

/-! Standard variable, atom and formula words embedded into the model
obey exactly the same tree predicate as arbitrary words. -/
namespace SIT.Scan.Grammar.Tallies

open Param (Model)
open Semantics.RingOps Words

variable (T : Tallies) (m : Model)

theorem var_tree (i : Nat) : (T.weight m).Tree (m.R.word (varWord i)) :=
  T.name_tree (Word.var_name m.ind _ i)

private theorem split (t : Tok) (xs : List Tok) :
    m.R.word (t :: xs) = m.R.word [t] ⋄ m.R.word xs := m.R.word_append m.ind [t] xs

theorem atom_tree (a : Atom) : (T.weight m).Tree (m.R.word (atomWord a)) := by
  cases a with
  | eq x y =>
    rw [atomWord,split,m.R.word_append m.ind]
    exact (T.arity .eq (by decide)).binary (T.var_tree m x) (T.var_tree m y)
  | zero x =>
    rw [atomWord,split]
    exact (T.arity .zero (by decide)).unary (T.var_tree m x)
  | succ x y =>
    rw [atomWord,split,m.R.word_append m.ind]
    exact (T.arity .succ (by decide)).binary (T.var_tree m x) (T.var_tree m y)
  | add x y z =>
    rw [atomWord,split,List.append_assoc,m.R.word_append m.ind,m.R.word_append m.ind]
    exact (T.arity .add (by decide)).ternary (T.var_tree m x) (T.var_tree m y) (T.var_tree m z)
  | mul x y z =>
    rw [atomWord,split,List.append_assoc,m.R.word_append m.ind,m.R.word_append m.ind]
    exact (T.arity .mul (by decide)).ternary (T.var_tree m x) (T.var_tree m y) (T.var_tree m z)
  | le x y =>
    rw [atomWord,split,m.R.word_append m.ind]
    exact (T.arity .le (by decide)).binary (T.var_tree m x) (T.var_tree m y)

theorem word_tree (a : Fm) : (T.weight m).Tree (m.R.word (word a)) := by
  induction a with
  | hole i => cases i
  | atom a => exact T.atom_tree m a
  | imp _ _ h g =>
    rw [Words.word,split,m.R.word_append m.ind]
    exact (T.arity .imp (by decide)).binary h g
  | iff _ _ h g =>
    rw [Words.word,split,m.R.word_append m.ind]
    exact (T.arity .iff (by decide)).binary h g
  | neg _ h =>
    rw [Words.word,split]
    exact (T.arity .neg (by decide)).unary h
  | all i _ h =>
    rw [Words.word,split,m.R.word_append m.ind]
    exact (T.arity .all (by decide)).binary (T.var_tree m i) h
  | bd i j _ h =>
    rw [Words.word,split,List.append_assoc,m.R.word_append m.ind,m.R.word_append m.ind]
    exact (T.arity .bd (by decide)).ternary (T.var_tree m i) (T.var_tree m j) h

end SIT.Scan.Grammar.Tallies
