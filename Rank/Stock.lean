import Rank.StockDecode
import Rank.ShelfStock
import Rank.Win
import Rank.Ultra

/-!
Standard catalogs transfer to the true arithmetic ultraproduct. Their
positive descriptions give a short unary certificate. The finite diagonal
gap then yields a model of exponential arithmetic with the same catalogs
at the new parameter and a short ordinary refutation.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form

theorem power_std (n : ℕ) : twoPow (m := Engine.std) n = (2^n : ℕ) := by
  induction n with
  | zero => exact twoPow_zero _
  | succ n ih =>
    have e := twoPow_succ (m := Engine.std) n
    rw [ih] at e
    rw [pow_succ']
    exact e

theorem freight_std {P : Signal} (h : SourceStock P) (s : ℕ) (u : 2^20 ≤ s) :
    freight P Engine.std s := by
  obtain ⟨t,a,b,c,e,g⟩ := supplied_std P h s u
  refine ⟨t,a,b,c,?_,supplied_change g ?_⟩
  · rw [lowPower_exact c]
    exact e.trans (power_std (8*s)).symm
  intro i l
  exact (power_std i).symm.trans (lowPower_exact (l.trans b)).symm

def asOutside (w : Sharp.World) : Outside :=
  ⟨⟨_,w.O,w.h.toBasic,w.hl⟩,Blocks.polynomial_of_successor w.h⟩

theorem freight_ultra {P : Signal} (p : Certified P) (h : SourceStock P) :
    freight P Ultra.model Ultra.s := by
  obtain ⟨A,_,v⟩ := freightReads p (singleIndex 5)
  let d := asOutside Ultra.world
  let e := asOutside (.ofModels (FragBuss.standard_models 0))
  apply (v d (fun _ => Ultra.s)).mp
  apply (Ultra.los A (fun i _ => i)).mpr
  exact Ultra.Often.tail (2^20) fun i g => (v e (fun _ => i)).mpr (freight_std h i g)

/-- A catalog for every seed in one common model with a short ordinary
refutation. The signal is certified uniformly on finite tables, and has
a standard interpretation on each requested domain. -/
theorem stock (P : Signal) (p : Certified P) (h : SourceStock P) :
    ∃ (m : Engine) (_ : Engine.Wide m) (s : m.X), Large s ∧
      (∃ w : T m, Tiny s (size w) ∧ refutes w) ∧ Stock P s := by
  obtain ⟨d,r,l,c,w⟩ := win (U := fun d x => freight P (outer d) x)
    (freightReads p (singleIndex 5)) Ultra.large Ultra.clean
    (freight_accept p Ultra.large (freight_ultra p h))
  exact ⟨base d,baseWide d,r,l,w,stockOfFreight ((freight_absolute p d r).mpr c)⟩

end
end Rank.Gap.Check
