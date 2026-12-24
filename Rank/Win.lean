import Rank.WinDeny

/-!
The finite diagonal gap, retaining an arbitrary short unary certificate.
A single common element in the intersection of the finite logarithmic
stages survives the change of model. A successful search transfers to
this intersection, where the refutation has the required size.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} [Engine.Wide m] {x y z n : m.X}

open Rank.Print Form


theorem win {U : UnaryTest} (a : FormulaFor (fun d σ => U d (σ 5))) (h : Large s)
    (con : ∀ w : T m, ¬refutes w) (g : Can s (fun d τ => U d (τ s))) :
    ∃ (d : Outside) (r : (base d).X), Large r ∧ U d (up d r) ∧
      ∃ w : T (base d), Tiny r (size w) ∧ refutes w := by
  obtain ⟨D⟩ := exists_diagonal
  obtain ⟨k,t⟩ := finite_challenges D a h con g
  have b (n : ℕ) : ∃ (d : Outside) (x : Y d), ∀ i ≤ n, challenge D U (k+2) i d x := by
    obtain ⟨d,x,l,c,q⟩ := t n
    exact ⟨d,x,fun i u => ⟨lt_of_le_of_lt (Nat.cast_le.mpr u) l,d.shrink u c,q⟩⟩
  obtain ⟨d,x,u⟩ := Point.compact (U := challenge D U (k+2))
    (challenge_formula D a _) b
  let r : (base d).X := ⟨x,fun i => (u i).2.1⟩
  have l : Large r := by
    intro i
    change up d (i:(base d).X) < x
    rw [up_nat]
    exact (u i).1
  obtain ⟨_,_,cert,y⟩ := u 0
  have e : found D.e (r*((k+2:ℕ):(base d).X)) := by
    apply (found_absolute d ..).mpr
    change found (up d _) (up d r * up d _)
    rw [up_nat,up_nat]
    exact y
  obtain ⟨w,z,p⟩ := D.refute (win_scale l (k+1)) e
  exact ⟨d,r,l,cert,w,win_tiny z,p⟩

end
end Rank.Gap.Check
