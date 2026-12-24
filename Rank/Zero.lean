import Rank.Exact

/-!
# Unconditional T zero one with MSP, for the literal directory checker
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} 


open Blocks (T Proves)
open SIT.Form (imp)

abbrev world (m : Sharp.World) : Blocks.World := ⟨m.D,m.O,m.h.toBasic,m.hl⟩

theorem zero_structural (m : Sharp.World) (p a : m.D) :
    m.O.sat (Blocks.pair p a) (functional (.ind 0)) ↔ Sharp.Syntax.proof m p a :=
  zero_exact (m := ofSharp m) m.h p a

theorem zero_read : Sharp.Exact Sharp.Syntax.proof (printed (.ind 0)).check :=
  fun m σ => ((reads (.ind 0)) (world m) σ).trans (zero_structural m _ _)

theorem zero_same (m : Sharp.World) (σ : Val m.D) :
    m.M.sat σ (printed (.ind 0)).check ↔ m.M.sat σ Sharp.Ordinary.checker.check :=
  (zero_read m σ).trans (Sharp.Ordinary.implementation.reads m σ).symm

theorem zero_replay (A : Fm) :
    ∃ e, Proves (T 0) (UniformB.replaySentence (printed (.ind 0)) A e) :=
  (Sharp.Ordinary.invariant (t := printed (.ind 0)) zero_read).1 A

theorem zero_d3 (A : Fm) :
    Proves (T 0) (imp (box (.ind 0) A) (box (.ind 0) (box (.ind 0) A))) :=
  (Sharp.Ordinary.invariant (t := printed (.ind 0)) zero_read).2.1 A

theorem zero_sit : Proves (T 0) (goal (.ind 0)) :=
  (Sharp.Ordinary.invariant (t := printed (.ind 0)) zero_read).2.2


end
end Rank.Print

