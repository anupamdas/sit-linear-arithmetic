import Rank.Carrier
import Rank.Powers

/-!
# Floor and signed powers in the fraction field
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} 

namespace Carrier
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (V : Carrier m K)
  {x y a b c d u v : m.X} {j k : K} [Wide m]

/-- Add a denominator multiple before subtracting. This needs only
natural-number division, even for a negative rational. -/
def whole (a b c : m.X) := quot (cutSub (a+b*c) b) c

theorem round (a b : m.X) (l : 0 < c) :
    V.val (whole a b c) - V.val b ≤ (V.val a - V.val b)/V.val c ∧
    (V.val a - V.val b)/V.val c < V.val (whole a b c) - V.val b + 1 := by
  have h := cutSub_of_le (show b ≤ a+b*c from (k_le l b).trans le_add_self)
  have g := congrArg V.val h
  rw [V.add,V.add,V.mul] at g
  obtain ⟨s,t⟩ := quot_bound (cutSub (a+b*c) b) l
  have u := V.le.mpr s
  have v := V.lt.mpr t
  rw [V.mul] at u
  rw [V.mul,V.add,V.one] at v
  rw [le_div_iff₀ (V.pos.mpr l),div_lt_iff₀ (V.pos.mpr l)]
  unfold whole
  constructor <;> linarith

theorem has_floor (k : K) : ∃ j, V.Integer j ∧ j ≤ k ∧ k < j + 1 := by
  obtain ⟨a,b,c,l,rfl⟩ := V.fraction k
  exact ⟨_,⟨_,_,rfl⟩,V.round a b l⟩
def fl (k : K) := (V.has_floor k).choose

theorem floor_spec (k : K) : V.Integer (V.fl k) ∧ V.fl k ≤ k ∧ k < V.fl k + 1 :=
  (V.has_floor k).choose_spec

theorem fl_eq (h : V.Integer j) (b : j ≤ k ∧ k < j+1) : V.fl k=j := by
  obtain ⟨t,l,r⟩ := V.floor_spec k
  rcases lt_trichotomy j (V.fl k) with e|e|e
  · exact (not_lt.mpr ((V.jump h t e).trans l) b.2).elim
  · exact e.symm
  exact (not_lt.mpr ((V.jump t h e).trans b.1) r).elim

theorem fl_fix (h : V.Integer k) : V.fl k=k := V.fl_eq h ⟨le_rfl,by linarith⟩

theorem fl_ratio (a b : m.X) (l : 0 < c) :
    V.fl ((V.val a - V.val b)/V.val c) = V.val (whole a b c) - V.val b :=
  V.fl_eq ⟨_,_,rfl⟩ (V.round a b l)

theorem power_pair (k : K) : ∃ a b, V.fl k = V.val a - V.val b := (V.floor_spec k).1

def power (k : K) :=
  let h := V.power_pair k
  V.val (twoPow h.choose) / V.val (twoPow h.choose_spec.choose)

theorem power_eq (e : V.fl k = V.val a - V.val b) :
    V.power k = V.val (twoPow a)/V.val (twoPow b) := by
  let h := V.power_pair k
  let l := h.choose
  let r := h.choose_spec.choose
  have g : V.fl k = V.val l - V.val r := h.choose_spec.choose_spec
  have u : l + b = a + r := V.inj (by rw [V.add,V.add]; linarith)
  apply (div_eq_div_iff (V.pos.mpr (twoPow_pos r)).ne' (V.pos.mpr (twoPow_pos b)).ne').mpr
  rw [← V.mul,← V.mul,← twoPow_add,← twoPow_add,u]

theorem power_nat (x : m.X) : V.power (V.val x) = V.val (twoPow x) := by
  rw [V.power_eq (a := x) (b := 0) (by rw [V.fl_fix (V.nat _),V.zero,sub_zero]),
    twoPow_zero,V.one,div_one]

theorem pp (k : K) : 0 < V.power k :=
  div_pos (V.pos.mpr (twoPow_pos _)) (V.pos.mpr (twoPow_pos _))

theorem padd (g : V.Integer j) (h : V.Integer k) : V.power (j+k)=V.power j*V.power k := by
  have s := V.fl_fix g
  have t := V.fl_fix h
  have u := V.fl_fix (V.sub g (V.neg h))
  rw [sub_neg_eq_add] at u
  obtain ⟨a,b,rfl⟩ := g; obtain ⟨c,d,rfl⟩ := h
  rw [V.power_eq s,V.power_eq t,
    V.power_eq (a := a+c) (b := b+d) (u.trans (by rw [V.add,V.add]; ring)),
    twoPow_add,twoPow_add,V.mul,V.mul,div_mul_div_comm]
end Carrier


end
end Rank.Engine

