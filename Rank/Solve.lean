import Rank.Recipe

/-!
# Uniqueness across table widths and the unbounded solution graph
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Rule
variable (R : Rule m)

theorem agree {z a : m.X} (h : R.Done z n i) (g : R.Done a r j) (l : k < i) (b : k < j) :
    fetch z n k = fetch a r k := by
  have d : m.E (fun t => fetch z n t = fetch a r t) :=
    (fetch_elem (.const _) (.const _) (Part.id m).term).eq
      (fetch_elem (.const _) (.const _) (Part.id m).term)
  refine d.strong ?_
  intro t u ih
  rw [← (h t (u.trans_lt l)).2,← (g t (u.trans_lt b)).2]
  exact R.ext fun _ e => ih _ (before_text e)

def solve (w : T m) :=
  fetch (R.exists_table w.code).choose (R.width w.code) w.code

theorem previous {v : m.X} (h : R.Done v n i) (b : (w.code:m.X) < i) :
    R.solve w = prior v n w :=
  R.agree (R.exists_table w.code).choose_spec.2 h (next_iff.mpr le_rfl) b

theorem solves (w : T m) : R.solve w = R.step R.solve w := by
  have e := (R.exists_table w.code).choose_spec.2
  have g := (e w.code (next_iff.mpr le_rfl)).2
  rw [as_text] at g
  exact g.symm.trans (R.ext fun y t => (R.previous e (next_iff.mpr (code_shorter t).le)).symm)

theorem solution_bound (w : T m) : size (R.solve w) ≤ R.cost*size w := by
  have e := ((R.exists_table w.code).choose_spec.2 w.code (next_iff.mpr le_rfl)).1
  rwa [as_text] at e

theorem graph (w y : T m) : R.solve w=y ↔
    ∃ v, v < twoPow ((w.code+1)*R.width w.code) ∧
      R.Done v (R.width w.code) (w.code+1) ∧ fetch v (R.width w.code) w.code = y := by
  constructor
  · obtain ⟨v,b,g⟩ := R.exists_table w.code
    intro h
    exact ⟨v,(le_twoPow ..).mp b,g,(R.previous g (next_iff.mpr le_rfl)).symm.trans h⟩
  rintro ⟨v,_,g,e⟩
  exact (R.previous g (next_iff.mpr le_rfl)).trans e

theorem elementary {A : Type} [Variables m A] [Boxed m A] {f : A → T m} (a : WD f) :
    WD (fun x => R.solve (f x)) := by
  refine WD.of_graph ((Dfn.const R.cost).mul a.size) (fun _ => R.solution_bound _) ?_
  simp only [R.graph]
  have d := a.code
  have h : m.Dfn (fun x => R.width (f x).code) := by unfold width; words_elem
  apply Dfn.ex_lt
  · exact (((d.add (.const 1)).mul h).twoPow).lift
  apply E.and
  · exact R.done_elem (Part.id m).snd.term h.lift.lift ((d.add (.const 1)).lift.lift)
  · exact (fetch_elem (Part.id m).snd.term h.lift.lift d.lift.lift).eq
      (WD.text (Part.id m).snd.term.lift)

end Rule


end
end Rank.Warp

