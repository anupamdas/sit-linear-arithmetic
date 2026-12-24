import Rank.Pind
import Rank.Separation

/-!
# Embedding the checker coordinates in the ambient ordered field
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {v' : m.X}


theorem plus (x y : m.X) : V.val (x+y) = V.val x + V.val y := V.add _ _
theorem times (x y : m.X) : V.val (x*y) = V.val x * V.val y := V.mul _ _
theorem vz : V.val 0 = 0 := V.zero
theorem vo : V.val 1 = 1 := V.one
theorem ve : V.val x ≤ V.val y ↔ x ≤ y := (V.order _ _).symm
theorem vt : V.val x < V.val y ↔ x < y := (lt_iff_not_ge _ _).trans (not_congr V.ve)
theorem vn (n : ℕ) : V.val n = (n:K) := by
  induction n with
  | zero => rw [Nat.cast_zero,Nat.cast_zero,V.vz]
  | succ n h => rw [Nat.cast_succ,Nat.cast_succ,V.plus,h,V.vo]
theorem num (n : ℕ) [n.AtLeastTwo] :
    V.val (OfNat.ofNat n) = (OfNat.ofNat n:K) := V.vn n

theorem vpos : 0 < V.val x ↔ 0 < x := by rw [← V.vz,V.vt]
theorem lower : 1 ≤ V.val x ↔ 1 ≤ x := by rw [← V.vo,V.ve]

theorem lift_edge (e : m.lang.boundary j v') : V.val (v'+1) = A.P (V.val j) := by
  obtain ⟨f,g⟩ := (edge _ _).mp e
  rw [← f]
  exact V.boundary (by rw [f]; exact g)

include V in
theorem all_small (x : m.X) : Small x := by
  obtain ⟨y,h⟩ := V.full _ (A.pint (V.int x) (V.nn x)) (A.ppos _).le
  have b := V.limit y
  rw [h] at b
  exact ⟨y,le_of_not_gt fun t => not_le.mpr b (A.pmono (V.int _) (V.int _) (V.vt.mpr t).le)⟩

theorem lift_pair (x y : m.X) :
    V.val (m.lang.cantor x y) = cantor (V.val x) (V.val y) := by
  have a := congrArg V.val (twice_cantor x y)
  simp only [V.times,V.plus,V.vo,V.num] at a
  unfold cantor
  linarith

theorem lift_length (p : 0 < x) : A.Length (V.val x) (V.val (m.R.len x)) := by
  refine ⟨V.int _,V.lower.mpr (pos_iff.mp (lpos p)),V.limit _,?_⟩
  obtain ⟨i,e⟩ := pred (lpos p)
  have b : A.P (V.val i) ≤ V.val x := by
    apply le_of_not_gt
    intro g
    have t : m.R.len x ≤ i := (V.length ..).mpr g
    counting
  rw [← e,V.plus,V.vo,A.psucc (V.int _)]
  linarith


end
end Rank.Face

