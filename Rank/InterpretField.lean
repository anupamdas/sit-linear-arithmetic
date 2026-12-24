import Rank.RatTerms

/-!
# A model of the exact ordered-field hypotheses, including induction
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} 

namespace Carrier
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (V : Carrier m K)
  {x y a b c d u v : m.X} {j k : K} [Wide m]

theorem Graph.abs {f : K → K} (h : V.Graph f) : V.Graph (fun i => |f i|) := by
  have k := (Graph.const V 0).le h
  obtain ⟨a,b,c,u,v,w,l,F⟩ := h
  refine ⟨_,_,_,Dfn.split k u v,Dfn.split k v u,w,l,fun x => ?_⟩
  dsimp only
  by_cases e : 0 ≤ f (V.val x)
  · rw [if_pos e,if_pos e,abs_of_nonneg e,F]
  rw [if_neg e,if_neg e,abs_of_neg (lt_of_not_ge e),F,← neg_div,neg_sub]

theorem elementary {f : K → K} (h : Expression V.fl V.power f) : V.Graph f := by
  induction h with
  | var => exact Graph.id V
  | val x => exact Graph.const V x
  | add _ _ l r => exact l.add r
  | sub _ _ l r => exact l.sub r
  | mul _ _ l r => exact l.mul r
  | div _ _ l r => simpa only [div_eq_mul_inv] using l.mul r.inv
  | mag _ e => exact Graph.abs V e
  | round _ e => exact e.floor
  | exp _ e => exact e.exp

def arithmetic : Binary K where
  Z := V.Integer
  fl := V.fl
  P := V.power
  zero := V.zero ▸ V.nat 0
  one := V.one ▸ V.nat 1
  sub := V.sub
  mul := V.times
  discrete := V.discrete
  floor_int x := (V.floor_spec x).1
  floor_le x := (V.floor_spec x).2.1
  floor_gt x := (V.floor_spec x).2.2
  ppos := V.pp
  pone := by rw [← V.one,V.power_nat,twoPow_one,V.digit]
  padd := V.padd
  pint h g := by
    obtain ⟨x,rfl⟩ := V.full h g
    rw [V.power_nat]
    exact V.nat _
  induction {f g} F G {_ _} s t l r init next := by
    obtain ⟨i,rfl⟩ := V.full s l
    obtain ⟨n,rfl⟩ := V.full t (l.trans r)
    have p := (V.elementary F).le (V.elementary G)
    refine p.up (V.le.mp r) init fun j a b h => ?_
    rw [V.add,V.one]
    exact next _ (V.nat _) (V.le.mpr a) (V.lt.mpr b) h

def face : Face V.arithmetic m.R where
  theory := level m
  val := V.val
  int := V.nat
  nn := V.nn
  full := fun _ => V.full
  zero := V.zero
  one := V.one
  add := V.add
  mul := V.mul
  order _ _ := V.le.symm
  length x i := by
    change m.R.len x ≤ i ↔ V.val x < V.power (V.val i)
    rw [V.power_nat,V.lt,le_twoPow]

end Carrier


end
end Rank.Engine

