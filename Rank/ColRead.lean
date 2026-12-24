import Rank.Columns

/-!
# Definability of random access to a word table
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


theorem cell_elem (a : m.Dfn i) (b : m.Dfn j) (d : m.Dfn k) :
    m.Dfn (fun x => cell (i x) (j x) (k x)) := by
  apply Dfn.of_graph
  · intro z
    obtain ⟨v,e⟩ := b.estimate z
    exact ⟨twoPow v,fun x l => ((le_twoPow ..).mp
      ((cell_slice ..).1.trans (e x l))).le⟩
  have s : m.E (fun x : A × m.X => Slice (i x.1) (k x.1*j x.1) (j x.1) x.2) := by
    unfold Slice
    words_elem <;> first | exact a.lift.lift | exact b.lift.lift | exact d.lift.lift
  exact s.congr fun x => ⟨fun h => (cell_slice ..).unique h,fun h =>
    h ▸ cell_slice _ _ _⟩

theorem fetch_elem (a : m.Dfn i) (b : m.Dfn j) (d : m.Dfn k) :
    WD (fun x => fetch (i x) (j x) (k x)) :=
  WD.text (cell_elem a b d)

theorem prior_elem (a : m.Dfn i) (b : m.Dfn j) (d : WD u) :
    WD (fun x => prior (i x) (j x) (u x)) :=
  fetch_elem a b d.code


end
end Rank.Warp

