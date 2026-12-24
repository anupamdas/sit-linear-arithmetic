import SIT.FragGuardDepth

/-!
# Guard-aware marking in nonstandard streams

There is a single enlargement of the initial marking. The implication
below a recognized guard binder is kept and all formula positions of
its guard are kept. Its arbitrary tail is left as a hole. A new mark
inside the guard already brings along all of its own descendants.
-/

namespace SIT.FragTable.Tree
variable {m : Model} {T : Tree} {n : m.D} {p a b c : m.R.Word} {s t : Path} {d : Nat}

theorem reach_append (h : T.reach m n s a b) (g : T.reach m n t b c) :
    T.reach m n (s ++ t) a c := by
  induction s generalizing a with
  | nil => exact (show a = b from h).symm ▸ g
  | cons i s ih =>
    obtain ⟨u,hu,hb⟩ := h
    exact ⟨u,hu,ih hb⟩

theorem marked_reach (h : T.marked m n p d a) (g : T.reach m n s a b) :
    T.marked m n p (d + s.length) b := by
  obtain ⟨t,ht,r,u,hr,ha⟩ := h
  refine ⟨t ++ s,mem_paths.mpr ?_,r,u,hr,reach_append ha g⟩
  rw [List.length_append]
  exact Nat.add_le_add_right (mem_paths.mp ht) _

end SIT.FragTable.Tree

namespace SIT.FragCheck.GuardMark
open FragPresentation FragScan FragScan.Grammar Words
open FragTable (Model Tree paths mem_paths)
noncomputable section
variable {m : Model} {L : Fm} {x a b c g p : m.R.Word} {n : m.D} {d : Nat}

def under (L : Fm) (n : m.D) (g b : m.R.Word) :=
  ∃ s ∈ paths (Marking.guardHeight L + 6), tree.reach m n s g b

def extra (L : Fm) (n : m.D) (u b : m.R.Word) :=
  ∃ x g a, u = m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a ∧
    Guard L x g ∧ tallies.form m a ∧
    (b = m.R.word [.imp] ⋄ g ⋄ a ∨ under L n g b)

def marked (L : Fm) (p : m.R.Word) (n : m.D) (d : Nat) (b : m.R.Word) :=
  tree.marked m n p d b ∨ ∃ u, tree.marked m n p d u ∧ extra L n u b

theorem old (L : Fm) (h : tree.marked m n p d b) : marked L p n d b := Or.inl h

theorem below (hg : Guard L x g) {s : FragTable.Path} (h : tree.reach m n s g b) :
    under L n g b :=
  ⟨s,mem_paths.mpr (depth hg h),h⟩

private theorem imp_child (n : m.D) (hf : tallies.form m g) (ha : tallies.form m a) :
    tree.child m n false (m.R.word [.imp] ⋄ g ⋄ a) g :=
  FragTable.Grammar.imp_child (F := tallies.grammar) hf ha false

private theorem all_child (n : m.D) (hg : Guard L x g) (hf : tallies.form m g)
    (ha : tallies.form m a) :
    tree.child m n false (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a)
      (m.R.word [.imp] ⋄ g ⋄ a) :=
  FragTable.Grammar.all_child (F := tallies.grammar) hg.1.1 (tallies.form_imp hf ha)

theorem closure (h : marked L p n d (m.R.word [.all] ⋄ x ⋄ m.R.word [.imp] ⋄ g ⋄ a))
    (hg : Guard L x g) (hf : tallies.form m g) (ha : tallies.form m a) :
    marked L p n d (m.R.word [.imp] ⋄ g ⋄ a) ∧
      ∀ {s b}, tree.reach m n s g b → marked L p n d b := by
  rcases h with h | ⟨u,hu,y,v,w,e,gv,hw,e' | ⟨s,_,hs⟩⟩
  · exact ⟨Or.inr ⟨_,h,x,g,a,rfl,hg,ha,Or.inl rfl⟩,
      fun h' => Or.inr ⟨_,h,x,g,a,rfl,hg,ha,Or.inr (below hg h')⟩⟩
  · have bad := (FragWord.Word.same_cut m.ind e' rfl).1
    exact False.elim ((by decide : Tok.all ≠ .imp) (List.cons.inj (m.R.word_inj bad)).1)
  · have imp := Tree.reach_child hs (all_child n hg hf ha)
    have gu := Tree.reach_child imp (imp_child n hf ha)
    exact ⟨Or.inr ⟨_,hu,y,v,w,e,gv,hw,Or.inr (below gv imp)⟩,
      fun h' => Or.inr ⟨_,hu,y,v,w,e,gv,hw,Or.inr (below gv (Tree.reach_append gu h'))⟩⟩

/-- Use the existing slots at the indicated enlarged depth to pay for
the added marks. No additional occurrences of an equal word are charged. -/
theorem subset (h : marked L p n d b) :
    tree.marked m n p (d + Marking.guardHeight L + 8) b := by
  rcases h with h|⟨_,hu,x,g,a,rfl,hg,ha,hb⟩
  · exact Tree.marked_mono h (by omega)
  have hf := guard_form hg
  have im := Tree.marked_child hu (all_child n hg hf ha)
  rcases hb with rfl|⟨s,hs,he⟩
  · exact Tree.marked_mono im (by omega)
  have g' := Tree.marked_child im (imp_child n hf ha)
  exact Tree.marked_mono (Tree.marked_reach g' he) (by have := mem_paths.mp hs; omega)

theorem child_subset {i : Bool} (h : marked L p n d a) (he : tree.child m n i a b) :
    tree.marked m n p (d + Marking.guardHeight L + 9) b :=
  Tree.marked_child (subset h) he

end
end SIT.FragCheck.GuardMark
