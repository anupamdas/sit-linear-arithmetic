import Rank.Cross
import Rank.WholeUpper
import Bridge.Mixed

/-!
# Successor induction proves internal SIT for the polynomial-induction calculus
-/

namespace Rank.Whole
open Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} 


open SIT.Sharp.Recast
open Blocks (S T Proves)


theorem calibrated : Blocks.Calibrated (Flat.functional .pind) S := by
  intro p a
  have x := same (halfRating (m := ofSharp (.ofModels (FragBuss.standard_models 0)))
    (FragBuss.standard_models 0)) p a
  exact x.trans (Print.calibrated p a)

theorem correct : Blocks.Correct (Flat.box .pind) := calibrated.correct (Flat.reads .pind)
theorem d1 {A : Fm} (p : Blocks.Proves S A) : Blocks.Proves S (Flat.box .pind A) :=
  (Flat.reads .pind).reflect (Flat.bounded .pind) (fun σ => (correct _ σ).mpr p)

theorem direct : Direct (Flat.printed .pind) :=
  fun m p a => ((Flat.reads .pind).test (world m) p a).trans ((halfRating (m := ofSharp m) m.h).flat_exact p a)

theorem mixed (a : Fm) : Blocks.MixedAt (Flat.printed .pind) a :=
  direct.mixed (calibrated.nS (Flat.reads .pind) (Flat.bounded .pind)) a

theorem T_on_S_d3 (i : ℕ) (a : Fm) :
    Proves (T i) (Form.imp (Flat.box .pind a) (Flat.box .pind (Flat.box .pind a))) :=
  Blocks.mixed_d3 (Flat.reads .pind) (Flat.bounded .pind) (calibrated.nS (Flat.reads .pind) (Flat.bounded .pind))
    direct.distribution (mixed a) i

/-- This is literally the same sentence as in the lower-bound question. -/
theorem T_on_S (i : ℕ) : Proves (T i) (Flat.goal .pind) :=
  Blocks.mixed_sit (Flat.reads .pind) (Flat.bounded .pind) (calibrated.nS (Flat.reads .pind) (Flat.bounded .pind))
    direct.distribution (mixed _) i


end
end Rank.Whole


