import Rank.LedgerCore
import Rank.TrimBuilt
import Rank.StockCore

/-! # The finite structure needed by replay -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}


open FragCheck.Pattern (Occurs)
variable [Engine.Wide m]

def Covers (L : MarksOn m) (x : T m) : Prop :=
  ∀ y, Occurs (S0 m) y x → L 0 y.code

structure Accepts (L : MarksOn m) (ps fs : List Fm) : Prop where
  inc : ∀ a ∈ ps, L 0 (Warp.std m a).code → L 4 (Warp.std m a).code
  out : ∀ a ∈ fs, ¬L 4 (Warp.std m a).code
  ax : ∀ x : T m, Covers L x → Formed x → (lab m).ax x → L 4 x.code
  mp : ∀ x y : T m, L 0 x.code → L 0 y.code → Formed y → Covers L y →
    L 4 x.code → L 4 (im x y).code → L 4 y.code
  gen : ∀ x y : T m, Covers L (al x y) → x.isName → L 4 y.code → L 4 (al x y).code

def PreparedFor (P : Signal) (s : m.X) :=
  ∀ (t n : m.X) (ys : List (T m)), 1 ≤ t → t ≤ s → (ys.length : m.X)*t ≤ s →
    (∀ y ∈ ys, size y ≤ t) → Linear s n →
    ∃ L : MarksOn m, P m L ∧ (∀ i, m.E (fun x => L i x)) ∧
      (∀ y, size y ≤ t → Covers L y) ∧ (∀ y, Trim.Built n ys y → Covers L y)

end
end Rank.Gap.Check

