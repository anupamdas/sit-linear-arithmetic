import Rank.LedgerCore

/-!
The catalog at each seed supplies a finite-height family of strings
and a labelled universe containing all the required slices.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form


def Stock [Engine.Wide m] (P : Signal) (s : m.X) :=
  ∀ seed, seed ≤ twoPow (8*s) →
  ∃ R : MarksOn m, P m R ∧ (∀ i, m.E (fun x => R i x)) ∧
  ∃ H : m.X → m.X → Prop, (∀ x, m.E (fun l => H l x)) ∧
  let k := m.R.len (m.R.len (m.R.len s))+4
  let u := s*s
  (∀ x, x ≤ twoPow (8*s) → H 0 x) ∧
  (∀ i j, i ≤ 8*s → j ≤ 8*s → H k (field seed i j)) ∧
  (∀ i, i<u → H k (twoPow i)) ∧
  (∀ x, x ≤ s → H k x) ∧
  (∀ l x, H (l+1) x → H l x) ∧
  (∀ l x y, H (l+1) x → H (l+1) y → m.R.len (concatenate x y) ≤ u →
    H l (concatenate x y)) ∧
  (∀ x, H 0 x → R 0 x ∧ ∀ i j, i≤u → j≤u → R 0 (field x i j + twoPow j))

def onShelf (n w z l x : m.X) :=
  ∃ i, i ≤ n ∧ key w z i = x ∧ flagAt w z i = l

def room (b : m.X) := ((b*b)*(b*b))*((b*b)*(b*b))

def storage (n w : m.X) := ((n+n)+2)*w

def depthOf (s : m.X) := m.R.len (m.R.len (m.R.len s))+4

end
end Rank.Gap.Check
