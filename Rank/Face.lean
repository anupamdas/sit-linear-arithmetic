import Rank.ClosedGrid
import Blocks.LengthSupply

/-!
# Reading a functional model in the ordered field

We require the field embedding of the ambient arithmetic, its integer
part and the meaning of its length. The quotient and bit conclusions
then follow from the actual MSP graph law of the Lean project.
-/

namespace Rank
open SIT SIT.FragBuss SIT.Sharp

variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {R : Ops D}

structure Face (A : Binary K) (R : Ops D) where
  theory : R.Models 0
  val : D → K
  int (x : D) : A.Z (val x)
  nn (x : D) : 0 ≤ val x
  full : ∀ k, A.Z k → 0 ≤ k → ∃ x, val x = k
  zero : val R.zero = 0
  one : val R.one = 1
  add (x y) : val (R.add x y) = val x + val y
  mul (x y) : val (R.mul x y) = val x * val y
  order (x y) : R.le x y ↔ val x ≤ val y
  length (x i) : R.le (R.len x) i ↔ val x < A.P (val i)

namespace Face
variable (V : Face A R) {x y i j u : D}

theorem inj : Function.Injective V.val := by
  intro x y e
  exact V.theory.discrete.antisymm ((V.order ..).mpr e.le) ((V.order ..).mpr e.ge)

theorem succ (i : D) : V.val (R.succ i) = V.val i + 1 :=
  (V.add ..).trans (by rw [V.one])

theorem limit (x : D) : V.val x < A.P (V.val (R.len x)) :=
  (V.length ..).mp (V.theory.discrete.refl _)

theorem least {k : K} (h : A.Z k) (l : 0 ≤ k) (e : V.val x < A.P k) :
    V.val (R.len x) ≤ k := by
  obtain ⟨i,rfl⟩ := V.full _ h l
  exact (V.order ..).mp ((V.length x i).mpr e)

theorem boundary (h : R.len (R.succ u) = R.succ (R.len u)) :
    V.val (R.succ u) = A.P (V.val (R.len u)) := by
  refine le_antisymm ?_ ?_
  · have a := A.step (V.int u) (A.pint (V.int _) (V.nn _)) (V.limit u)
    rwa [V.succ]
  · apply le_of_not_gt
    intro bad
    have e := (V.length ..).mpr bad
    rw [h] at e
    exact V.theory.discrete.succ_gt _ e

theorem shift (x i : D) : V.val (R.msp x i) = A.part (V.val x) (V.val i) := by
  rcases (V.theory.msp_iff x i _).mpr rfl with ⟨⟨_,rfl,h⟩,eq⟩|⟨u,_,e,b,l,r⟩
  · rw [eq,V.zero]
    have u := (V.length ..).mp h
    exact (A.floor_eq A.zero (div_nonneg (V.nn x) (A.ppos _).le)
      (by rw [zero_add,div_lt_iff₀ (A.ppos _),one_mul]; exact u)).symm
  have bv : V.val (R.succ u) = A.P (V.val i) := by rw [← e,V.boundary (by rwa [e])]
  rw [V.order,V.mul,bv] at l
  rw [V.order,V.mul,bv,V.succ] at r
  exact (A.floor_eq (V.int _) ((le_div_iff₀ (A.ppos _)).mpr l)
    ((div_lt_iff₀ (A.ppos _)).mpr (lt_of_not_ge r))).symm

include V in
theorem half_shift (x : D) : R.half x = R.msp x R.one := by
  simpa only [V.theory.toBasic.msp_zero,V.theory.discrete.succ_zero] using
    (V.theory.toBasic.msp_succ x R.zero).symm

theorem read_bit (x i : D) : Bit R x i ↔ A.bit (V.val x) (V.val i) := by
  rw [Bit,← V.inj.eq_iff,V.succ,V.add,V.shift,V.shift,V.succ,←two_mul]
  rfl

include V in
theorem high (x : D) : R.len x = R.zero ∨ ∃ i, R.len x = R.succ i ∧ Bit R x i := by
  by_cases h : x = R.zero
  · exact .inl ((len_zero_iff V.theory x).mpr h)
  have a := len_half V.theory h
  exact .inr ⟨_,a.symm,bit_top V.theory a⟩

theorem bound {k : K} (hk : A.Z k) (lk : 0 ≤ k)
    (b : ∀ i, Bit R x i → V.val i < k) : V.val (R.len x) ≤ k := by
  rcases V.high x with e|⟨i,e,u⟩
  · rwa [e,V.zero]
  · rw [e,V.succ]
    exact A.step (V.int i) hk (b i u)

end Face
end Rank
