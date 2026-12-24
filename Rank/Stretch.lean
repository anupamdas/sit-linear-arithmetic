import Rank.Distance

/-!
# An injection fixing a standard initial segment of the printed names
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


structure Plan (m : Engine) [Engine.Wide m] where
  r : m.X
  large : ∀ k : ℕ, (k:m.X) < r
  keep : ℕ
  enough : 4 ≤ keep
  cap : ℕ
  room : 10*(keep+1) ≤ cap

namespace Plan
variable (p : Plan m)
abbrev K : m.X := p.keep
abbrev C : m.X := p.cap
abbrev slack := p.K+1

theorem high (n : ℕ) : (n : m.X) < p.r := p.large n
theorem pos : 0 < p.r := by simpa using p.high 0
theorem one : 1 < p.r := by simpa using p.high 1
theorem wide : 10*p.slack ≤ p.C := by
  have e : ((10*(p.keep+1) : ℕ) : m.X) ≤ p.C := Nat.cast_le.mpr p.room
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using e

theorem floor : 1 ≤ p.slack := le_add_self
theorem capacity : 10 ≤ p.C := by counting [p.floor,p.wide]

def increase (i : m.X) : m.X := if i ≤ p.K then i else i*p.r

theorem larger (i : m.X) : i ≤ p.increase i := by
  rw [increase]; split
  · exact le_rfl
  · exact k_le p.pos i

theorem inject : Function.Injective p.increase := by
  intro i j h
  unfold increase at h
  split at h <;> split at h
  · exact h
  · rename_i u v
    exact (v ((k_le p.pos j).trans (h.ge.trans u))).elim
  · rename_i u v
    exact (u ((k_le p.pos i).trans (h.le.trans v))).elim
  · exact mul_right_cancel₀ p.pos.ne' h

theorem close (i : m.X) : Near p.r p.K (p.increase i) := by
  rw [increase]; split
  · exact .small _ ‹_›
  exact .exact ⟨_,rfl⟩ _

def rename (x : T m) := var (p.increase (cutSub (size x) 1))

theorem rename_var (i : m.X) : p.rename (var i) = var (p.increase i) := by
  have h : cutSub (i+1) 1 = i := (cutSub_spec ..).mpr (.inl (add_comm _ _))
  rw [rename,var_size,h]

theorem rename_std {n : ℕ} (b : n ≤ p.keep) : p.rename (letter m n) = letter m n := by
  rw [← var_nat,p.rename_var,increase,if_pos (show (n:m.X) ≤ p.K from Nat.cast_le.mpr b)]

theorem special {n : ℕ} (b : n ≤ 4) : p.rename (letter m n) = letter m n :=
  p.rename_std (b.trans p.enough)

theorem rename_inj (h : x.isName) (g : y.isName) : p.rename x = p.rename y ↔ x=y := by
  obtain ⟨i,rfl⟩ := var_index h
  obtain ⟨j,rfl⟩ := var_index g
  rw [p.rename_var,p.rename_var,var_eq,var_eq,p.inject.eq_iff]

theorem renames (x : T m) : (p.rename x).isName := is_var _
theorem near_name (x : T m) : Band p.r p.slack (p.rename x) := .var (p.close _)
theorem name_size (h : x.isName) : size (p.rename x) ≤ p.r*size x := by
  obtain ⟨i,rfl⟩ := var_index h
  rw [p.rename_var,var_size,var_size,mul_add,mul_one,mul_comm p.r i]
  refine add_le_add ?_ p.one.le
  unfold increase
  split
  · exact k_le p.pos _
  · exact le_rfl

end Plan

end
end Rank.Warp

