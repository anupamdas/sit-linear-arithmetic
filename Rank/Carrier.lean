import Rank.NaturalOps
import Rank.Face

/-!
# An ordered fraction field carrying the arithmetic model
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} 


structure Carrier (m : Engine) (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  val : m.X → K
  zero : val 0 = 0
  one : val 1 = 1
  add : ∀ x y, val (x+y) = val x+val y
  mul : ∀ x y, val (x*y) = val x*val y
  le : ∀ {x y}, val x ≤ val y ↔ x ≤ y
  fraction : ∀ k, ∃ a b c, 0 < c ∧ k = (val a-val b)/val c

namespace Carrier
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (V : Carrier m K)
  {x y a b c d u v : m.X} {j k : K}

theorem lt : V.val x < V.val y ↔ x < y := by rw [← not_le,V.le,not_le]
theorem inj : Function.Injective V.val :=
  fun _ _ e => (V.le.mp e.le).antisymm (V.le.mp e.ge)
theorem nn (x : m.X) : 0 ≤ V.val x := by rw [← V.zero,V.le]; exact Engine.nn _
theorem pos : 0 < V.val x ↔ 0 < x := by rw [← V.zero,V.lt]
theorem step (e : V.val x < V.val y) : V.val x+1 ≤ V.val y := by
  rw [← V.one,← V.add,V.le]
  exact Engine.step (V.lt.mp e)
theorem digit : V.val 2 = 2 := by
  rw [show (2 : m.X) = 1+1 by norm_num,V.add,V.one,one_add_one_eq_two]

def Integer (k : K) := ∃ a b, k = V.val a - V.val b
theorem nat (x : m.X) : V.Integer (V.val x) := ⟨x,0,by rw [V.zero,sub_zero]⟩
theorem neg (h : V.Integer j) : V.Integer (-j) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨b,a,by ring⟩
theorem sub (g : V.Integer j) (h : V.Integer k) : V.Integer (j-k) := by
  obtain ⟨a,b,rfl⟩ := g; obtain ⟨x,y,rfl⟩ := h
  exact ⟨a+y,b+x,by rw [V.add,V.add]; ring⟩
theorem times (g : V.Integer j) (h : V.Integer k) : V.Integer (j*k) := by
  obtain ⟨a,b,rfl⟩ := g; obtain ⟨x,y,rfl⟩ := h
  exact ⟨a*x+b*y,a*y+b*x,by simp only [V.add,V.mul]; ring⟩
theorem full (h : V.Integer k) (w : 0 ≤ k) : ∃ x, V.val x=k := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨x,rfl⟩ := diff (V.le.mp (sub_nonneg.mp w))
  exact ⟨x,by rw [V.add]; ring⟩

theorem discrete (h : V.Integer k) (e : k ≠ 0) : 1 ≤ |k| := by
  have g : V.Integer |k| := by
    rcases le_total 0 k with u|u
    · rw [abs_of_nonneg u]; exact h
    · rw [abs_of_nonpos u]; exact V.neg h
  obtain ⟨x,t⟩ := V.full g (abs_nonneg _)
  have r := abs_pos.mpr e
  rw [← t] at r ⊢
  rw [← V.one,V.le]
  exact pos_iff.mp (V.pos.mp r)

theorem jump (g : V.Integer j) (h : V.Integer k) (u : j < k) : j+1 ≤ k := by
  have a := V.discrete (V.sub h g) (sub_ne_zero.mpr u.ne')
  rw [abs_of_pos (sub_pos.mpr u)] at a
  linarith

end Carrier


end
end Rank.Engine

