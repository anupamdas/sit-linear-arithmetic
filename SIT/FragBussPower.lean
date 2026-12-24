import SIT.FragBussRing

/-!
# Power arithmetic in every positive smash-free Buss fragment

The two explicit induction formulas quantify only over bounded numbers.
The operand against which they are bounded is a parameter. The individual
instances from FragLengthPower therefore hold without additional hypotheses.
-/
namespace SIT.FragBuss

open FragLength Semantics

def Formula.pair (a b : Formula) : Formula := neg (imp a (neg b))

theorem Ops.sat_pair {D : Type} (R : Ops D) (σ : Val D) (a b : Formula) :
    R.sat σ (a.pair b) ↔ R.sat σ a ∧ R.sat σ b := by
  classical
  simp [Formula.pair, Ops.sat]

/-- 0 = stage, 1 = bound p, 2 = proposed odd divisor d, 3 = index j.
    Witnesses 4–6 are the current jump, quotient and predecessor. -/
def descend : Formula :=
  .imp (.le (.var 0) (.var 3))
    (.bex 4 (.var 1) (.bex 5 (.var 1) (.bex 6 (.var 1)
      (.pair (.eq (.mul (.var 2) (.var 5)) (.var 4))
        (.pair (.eq (.succ (.var 6)) (.var 4))
          (.pair (.eq (.len (.var 4)) (.succ (.len (.var 6))))
            (.eq (.add (.var 0) (.len (.var 6))) (.var 3))))))))

theorem descend_test : descend.test 1 = true := by decide

/-- 0 = stage, 1 = bound p, 2 = operand x, 3 = index j,
    4–5 = current jump and its predecessor. -/
def shift : Formula :=
  .imp (.le (.var 0) (.var 3))
    (.bex 4 (.var 1) (.bex 5 (.var 1)
      (.pair (.eq (.succ (.var 5)) (.var 4))
        (.pair (.eq (.len (.var 5)) (.var 0))
          (.pair (.eq (.len (.var 4)) (.succ (.var 0)))
            (.eq (.len (.mul (.var 2) (.var 4))) (.add (.len (.var 2)) (.var 0))))))))

theorem shift_test : shift.test 1 = true := by decide

namespace Ops.Models

variable {D : Type} {R : Ops D} {i : Nat} (h : R.Models i) (hi : 1 ≤ i)
include hi

theorem descent_ind (p d j : D) : Ind h.ring (h.lenOps.Descent p d j) := by
  let σ : Val D := fun k => if k = 1 then p else if k = 2 then d else j
  refine h.ind_iff descend (Formula.mono hi descend_test) σ ?_
  intro a
  simp [descend,sat_pair,Ops.sat,Ops.eval, Functional.Ops.succ,
    Semantics.set,σ,Len.Descent,Functional.Ops.graphs]

theorem shift_ind (p x j : D) : Ind h.ring (h.lenOps.Shift p x j) := by
  let σ : Val D := fun k => if k = 1 then p else if k = 2 then x else j
  refine h.ind_iff shift (Formula.mono hi shift_test) σ ?_
  intro a
  simp [shift,sat_pair,Ops.sat,Ops.eval, Functional.Ops.succ,
    Semantics.set,σ,Len.Shift,Functional.Ops.graphs]

variable {j k p q x : D}

theorem jump_pow (a : h.lenOps.Jump j p) : h.ring.Pow p :=
  a.pow (h.ind.weak hi) h.open_length (fun d => h.descent_ind hi _ d _)

theorem pow_jump (a : h.ring.Pow p) : ∃ j, h.lenOps.Jump j p :=
  Len.jump_of_pow h.open_length (h.ind.weak hi) (h.descent_ind hi) a

theorem jump_shift (a : h.lenOps.Jump j p) (hx : x ≠ R.zero) :
    R.len (R.mul x p) = R.add (R.len x) j := by
  have nz : x ≠ h.ring.emb 0 := by rwa [h.emb_zero]
  simpa using a.shift nz (h.shift_ind hi _ _ _)

theorem jump_mul (a : h.lenOps.Jump j p) (b : h.lenOps.Jump k q) :
    h.lenOps.Jump (R.add j k) (R.mul p q) := by
  simpa using a.product b (h.ind.weak hi) h.open_length (h.descent_ind hi) (h.shift_ind hi _ _ _)

end Ops.Models
end SIT.FragBuss
