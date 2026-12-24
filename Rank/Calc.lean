import Rank.Ordered

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} 


theorem incl_lit (n : ℕ) [n.AtLeastTwo] :
    incl (no_index (OfNat.ofNat n:m.X)) = (OfNat.ofNat n:m.Z) :=
  incl_ofNat n

/-- Transfer semiring comparisons to the difference ring. Discreteness
applies to strict hypotheses before the transfer. -/
macro "as_ints" : tactic => `(tactic|
  (try simp only [← Rank.Engine.step_iff] at *
   try simp only [← Rank.Engine.incl_le, ← Rank.Engine.incl_eq,
     Rank.Engine.incl_add,Rank.Engine.incl_mul,Rank.Engine.incl_zero,Rank.Engine.incl_one,
     Rank.Engine.incl_cast,Rank.Engine.incl_lit,Rank.Engine.incl_pow] at *))

macro "counting" : tactic => `(tactic| (as_ints <;> linarith))
macro "multiplying" : tactic => `(tactic| (as_ints <;> nlinarith))
macro "counting" " [" hs:term,* "]" : tactic => `(tactic|
  ($[have := $hs:term];*; as_ints <;> linarith))
macro "multiplying" " [" hs:term,* "]" : tactic => `(tactic|
  ($[have := $hs:term];*; as_ints <;> nlinarith))

example (x y z : m.X) (h : x + 1 ≤ z) (g : y + 1 ≤ x) : y + 2 ≤ z := by counting

example (x y : m.X) (h : x < 12) (a : y ≤ 3) : 3*x+y ≤ 36 := by counting

example (x y : m.X) (h : 3*x < 12) (a : y ≤ 3) : x*y ≤ 12 := by
  multiplying [nn y,nn x]


end
end Rank.Engine

