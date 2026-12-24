import Rank.StockCore

/-! The two tables, with a common capacity and record width. -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form

def contents (n w z q s seed b : m.X) (power : m.X → m.X) :=
  let H := onShelf n w z
  let R := has n w q
  let k := depthOf s
  let u := s*s
  (∀ x, x ≤ b → H 0 x) ∧
  (∀ i j, i ≤ 8*s → j ≤ 8*s → H k (field seed i j)) ∧
  (∀ i, i<u → H k (power i)) ∧
  (∀ x, x ≤ s → H k x) ∧
  (∀ l x, H (l+1) x → H l x) ∧
  (∀ l x y, H (l+1) x → H (l+1) y → m.R.len (concatenate x y) ≤ u →
    H l (concatenate x y)) ∧
  (∀ x, H 0 x → R 0 x ∧ ∀ i j, i≤u → j≤u → R 0 (field x i j + power j))

def supplied (P : Signal) (s b : m.X) (power : m.X → m.X) :=
  ∀ seed, seed ≤ b →
  let n := room b
  let w := s*s+20
  ∃ z, m.R.len z ≤ storage n w ∧
  ∃ q, m.R.len q ≤ storage n w ∧
    P m (has n w q) ∧ contents n w z q s seed b power

def SourceStock (P : Signal) :=
  ∀ U : Engine.std.X → Prop, ∃ R : MarksOn Engine.std, R 0 = U ∧
    (∀ i x, R i x → U x ∧ i ≤ 4) ∧ P Engine.std R

end
end Rank.Gap.Check
