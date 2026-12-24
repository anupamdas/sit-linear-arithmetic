import Rank.Pind
import Bridge.Mixed

/-!
# Successor induction proves internal SIT for the polynomial-induction calculus
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} 


open SIT.Sharp.Recast
open Blocks (S T Proves)

theorem direct : Direct (printed .pind) :=
  fun m p a => ((reads .pind).test (world m) p a).trans (pind_exact (m := ofSharp m) m.h p a)

theorem mixed (a : Fm) : Blocks.MixedAt (printed .pind) a :=
  direct.mixed (calibrated.nS (reads .pind) (bounded .pind)) a

theorem T_on_S_d3 (i : ℕ) (a : Fm) :
    Proves (T i) (Form.imp (box .pind a) (box .pind (box .pind a))) :=
  Blocks.mixed_d3 (reads .pind) (bounded .pind) (calibrated.nS (reads .pind) (bounded .pind))
    direct.distribution (mixed a) i

/-- This is literally the same sentence as in the lower-bound question. -/
theorem T_on_S (i : ℕ) : Proves (T i) (goal .pind) :=
  Blocks.mixed_sit (reads .pind) (bounded .pind) (calibrated.nS (reads .pind) (bounded .pind))
    direct.distribution (mixed _) i


end
end Rank.Print

