import Rank.CopyParse

/-!
# The original arithmetic, logical and induction axioms at the new location
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace Pane
variable (v' : Pane r J a U)
include v'


open ModelSchema (Kind Query extend)

theorem kind (b : s.stop ≤ r.top) (k : Kind) :
    (relocate r J a).kind U (atOffset a s) k ↔ r.kind U s k := by
  cases k
  · exact v'.copy.name b
  · exact v'.form b
  · exact v'.matrix b

theorem run (b : s.stop ≤ r.top) (g : ∀ i, (ρ i).stop ≤ r.top) (q : ModelSchema.Query) :
    (relocate r J a).run U (atOffset a s) q (fun j => atOffset a (ρ j)) ↔
      r.run U s q ρ := by
  induction q generalizing ρ with
  | bind k q ih =>
    rw [Region.run,Region.run]
    apply v'.copy.part b
    intro t _ _ l
    have e : extend (fun j => atOffset a (ρ j)) (atOffset a t) =
      fun j => atOffset a (extend ρ t j) := by funext j; cases j <;> rfl
    rw [bothL,bothL,v'.kind (l.trans b),e]
    apply and_congr Iff.rfl
    apply ih
    intro i
    cases i
    · exact l.trans b
    · exact g _
  | both q z i j =>
    rw [Region.run,Region.run,bothL,bothL,i g,j g]
  | either q z i j =>
    rw [Region.run,Region.run,eitherL,eitherL,i g,j g]
  | different i j => exact not_congr (v'.copy.same_span (g i) (g j))
  | matchWord e => exact v'.copy.expr b g e
  | basic =>
    rw [Region.run,Region.run,anyL,anyL]
    exact exists_congr fun x => and_congr Iff.rfl (v'.copy.literal b _)

theorem axioms (b : s.stop ≤ r.top) (l : s.start ≤ s.stop) :
    (relocate r J a).isAxiom U (atOffset a s) ↔ r.isAxiom U s :=
  v'.run (ρ := fun _ => ⟨s.start,s.start⟩) b (fun _ => l.trans b) (queries U)


end Pane


end
end Rank.Engine

