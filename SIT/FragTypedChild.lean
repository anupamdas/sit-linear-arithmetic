import SIT.FragModelChild
import SIT.FragTypedDef
import SIT.FragTypedIntro
import SIT.FragMatrixTyped
import SIT.FragTypedAnchor

/-!
# The concrete syntax tree for the marking pass

Typed arity trees supply an unconditional child test for the first-pass
table. For this grammar the bound parameter in the marking interface is
unused. All comparisons are of literal factors of the input.
-/
namespace SIT.FragScan.Grammar.Tallies
open FragTable (Model)

def grammar (T : Tallies) : FragTable.Grammar where
  form m _ := T.form m
  unambiguous := fun ha hb e => ha.prefix hb e
  defined := fun _ hx => T.form_def hx

theorem tree_defined (T : Tallies) (m : Model) : T.grammar.tree.Defined m :=
  T.grammar.tree_defined m

theorem child_inside {T : Tallies} {m : Model} {i : Bool} {n : m.D} {a b : m.R.Word}
    (h : T.grammar.tree.child m n i a b) : Inside b a := by
  obtain ⟨u,v,e⟩ := T.grammar.tree.inside h
  exact ⟨u,v,e.trans (assoc _ _ _)⟩

theorem child_form {T : Tallies} {m : Model} {i : Bool} {n : m.D} {a b : m.R.Word}
    (h : T.grammar.tree.child m n i a b) : T.form m b :=
  FragTable.Grammar.child_form h

theorem reach_form {T : Tallies} {m : Model} {s : FragTable.Path} {n : m.D} {a b : m.R.Word}
    (ha : T.form m a) (h : T.grammar.tree.reach m n s a b) : T.form m b := by
  induction s generalizing a with
  | nil => exact (show a = b from h) ▸ ha
  | cons i s ih =>
    obtain ⟨u,hu,hb⟩ := h
    exact ih (child_form hu) hb

end SIT.FragScan.Grammar.Tallies
