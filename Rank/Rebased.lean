import Rank.FormalEnds

/-!
# All marked separators still pass their checks
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace Ink
variable (v' : Ink I J a n U)
include v'


theorem flag (b : i ≤ n) (f : Print.Flag I i) : Print.Flag J (a+i) := by
  rcases f with rfl | ⟨j,rfl,h⟩
  · rw [add_zero]; exact v'.public
  rw [← add_assoc,Print.flag_next]
  exact (v'.mask _ (step_iff.mp b)).mpr h

theorem move_end (f : Bundle I U n) (b : i < n) (z : EndAt I i r) :
    Pane r J a U ∧ EndAt J (a+i) (relocate r J a) := by
  have h : r.top ≤ n := z.eq.le.trans (step b)
  have g := v'.pane z.setup (f.clean z.inp h) z.inp h
  have l : r.b ≤ n := le_self_add.trans h
  refine ⟨g,rfl,g.move.setup,(v'.copy.token b _).mpr z.sep,v'.flag l z.left,?_,?_,
    g.move.counters z.counters⟩
  · intro j x y m'
    change a+r.b ≤ j at x
    obtain ⟨k,rfl⟩ := diff (le_self_add.trans x)
    have e := (add_lt_add_iff_left _).mp y
    exact z.openAt k ((add_le_add_iff_left _).mp x) e
      ((v'.mask k (e.trans b)).mp m')
  · change a+r.b+r.m=a+i+1
    rw [add_assoc,← top r,z.eq,add_assoc]

theorem ending (f : Bundle I U n) (b : i < n) (z : I.ending U i) :
    J.ending U (a+i) := by
  obtain ⟨r,h,y⟩ := f.endAt b z
  obtain ⟨s,l⟩ := v'.move_end f b h
  exact l.send (v'.lines h.inp (h.eq.le.trans (step b)) s y)


end Ink


end
end Rank.Engine

