import SIT.FragMSPPlain

/-!
# Deriving monotonicity of binary length

Only the zero and two doubling equations are needed, together with
the division-by-two law and the discrete semiring axioms. A bad adjacent
pair at x would give a bad pair at some y with y+1 ≤ x. One ordinary
Σᵇ₁ induction bounds this descent by the original counterexample. The
remaining comparison is proved by open induction in the difference.
-/

namespace SIT.FragBuss.Ops
open Semantics
variable {D : Type} {R : Ops D} {i : Nat}

/-- Finite arithmetic hypotheses with the two redundant length laws removed. -/
structure PlainRecursion (R : Ops D) : Prop where
  discrete : R.Discrete
  half_iff (x y : D) : x = R.half y ↔ R.add x x = y ∨ R.succ (R.add x x) = y
  len_zero : R.len R.zero = R.zero
  len_even (x : D) : x ≠ R.zero → R.len (R.add x x) = R.succ (R.len x)
  len_odd (x : D) : R.len (R.succ (R.add x x)) = R.succ (R.len x)

structure Recursion (R : Ops D) : Prop extends R.PlainRecursion where
  msp_iff : R.ShiftLaw

namespace PlainRecursion
variable (h : R.PlainRecursion)

include h in
theorem len_one : R.len R.one = R.one := by
  simpa only [h.discrete.add_zero,h.discrete.succ_zero,h.len_zero] using h.len_odd R.zero

include h in
private theorem double_succ (x : D) :
    R.succ (R.succ (R.add x x)) = R.add (R.succ x) (R.succ x) := by
  unfold Functional.Ops.succ
  rw [← h.discrete.add_assoc (R.add x R.one),h.discrete.add_assoc x R.one x,
    h.discrete.add_comm R.one x,← h.discrete.add_assoc]

private def Bad (R : Ops D) (x : D) := ¬ R.le (R.len x) (R.len (R.succ x))

include h in
private theorem decrease {x : D} (b : Bad R x) :
    ∃ y, R.le (R.succ y) x ∧ Bad R y := by
  obtain ⟨y,half⟩ : ∃ y, R.add y y = x ∨ R.succ (R.add y y) = x :=
    ⟨_,(h.half_iff _ _).mp rfl⟩
  rcases half with rfl|rfl
  · exfalso
    apply b
    by_cases e : y = R.zero
    · rw [e,h.discrete.add_zero,h.len_zero]
      exact h.discrete.least _
    rw [h.len_even _ e,h.len_odd]
    exact h.discrete.refl _
  · refine ⟨y,(h.discrete.add_le _ _ R.one).mp ((h.discrete.le_iff _ _).mpr ⟨_,rfl⟩),?_⟩
    intro mono
    apply b
    rw [h.len_odd,h.double_succ,h.len_even _ (h.discrete.succ_ne_zero _)]
    exact (h.discrete.add_le _ _ R.one).mp mono

/-- With induction variable 0 and parameter 2, a smaller counterexample
    remains after the distance travelled is subtracted from the bound. -/
private def descent : Formula :=
  .bex 1 (.var 2) (.neg (.imp (.le (.add (.var 1) (.var 0)) (.var 2))
    (.le (.len (.var 1)) (.len (.succ (.var 1))))))

private theorem sat_descent (R : Ops D) (n j : D) :
    R.sat (set (fun _ => n) 0 j) descent ↔
      ∃ x, R.le x n ∧ R.le (R.add x j) n ∧ Bad R x := by
  simp only [descent,sat,eval,set_self,set_other (by decide : 0 ≠ 1),
    set_other (by decide : 2 ≠ 0),set_other (by decide : 2 ≠ 1),Bad,Classical.not_imp]

include h in
theorem len_succ (ind : R.PlainInduction 1) (n : D) :
    R.le (R.len n) (R.len (R.succ n)) := by
  apply Classical.byContradiction
  intro fail
  have start := (sat_descent R n R.zero).mpr
    ⟨n,h.discrete.refl _,by rw [h.discrete.add_zero]; exact h.discrete.refl _,fail⟩
  have reach := ind descent (by decide) (by decide) 0 (fun _ => n) start
  have far : R.sat (set (fun _ => n) 0 (R.succ n)) descent := by
    apply reach
    intro j hj
    obtain ⟨x,xn,xj,b⟩ := (sat_descent R n j).mp hj
    obtain ⟨y,yx,c⟩ := h.decrease b
    have ys : R.le y (R.succ y) := (h.discrete.le_iff _ _).mpr ⟨_,rfl⟩
    refine (sat_descent R n _).mpr ⟨y,h.discrete.trans ys (h.discrete.trans yx xn),?_,c⟩
    have e : R.add y (R.succ j) = R.add (R.succ y) j := by
      unfold Functional.Ops.succ
      rw [h.discrete.add_comm j R.one,h.discrete.add_assoc]
    rw [e]
    exact h.discrete.trans ((h.discrete.add_le _ _ j).mp yx) xj
  obtain ⟨x,_,e,_⟩ := (sat_descent R n _).mp far
  have lt : R.le (R.succ n) (R.add x (R.succ n)) :=
    (h.discrete.le_iff _ _).mpr ⟨x,h.discrete.add_comm _ _⟩
  exact h.discrete.succ_gt n (h.discrete.trans lt e)

include h in
theorem len_mono (ind : R.PlainInduction 1) {x y : D} (le : R.le x y) :
    R.le (R.len x) (R.len y) := by
  obtain ⟨d,rfl⟩ := (h.discrete.le_iff _ _).mp le
  let a : Formula := .le (.len (.var 1)) (.len (.add (.var 1) (.var 0)))
  have sat_a (j : D) : R.sat (set (fun _ => x) 0 j) a ↔
      R.le (R.len x) (R.len (R.add x j)) := Iff.rfl
  apply (sat_a d).mp
  apply ind a (by decide) (by decide) 0 (fun _ => x)
  · rw [sat_a,h.discrete.add_zero]
    exact h.discrete.refl _
  · intro j hj
    have e : R.add x (R.succ j) = R.succ (R.add x j) := (h.discrete.add_assoc ..).symm
    rw [sat_a,e]
    exact h.discrete.trans ((sat_a _).mp hj) (h.len_succ ind _)

include h in
theorem plainModel (hi : 1 ≤ i) (ind : R.PlainInduction i) : R.PlainModel i where
  discrete := h.discrete
  half_iff := h.half_iff
  len_zero := h.len_zero
  len_one := h.len_one
  len_even := h.len_even
  len_odd := h.len_odd
  len_mono := h.len_mono (fun a p ha => ind a p (Formula.mono hi ha))
  ind := ind

end PlainRecursion

namespace Recursion
variable (h : R.Recursion)
include h

theorem len_one : R.len R.one = R.one := h.toPlainRecursion.len_one

theorem len_succ (ind : R.Induction 1) (n : D) :
    R.le (R.len n) (R.len (R.succ n)) :=
  h.toPlainRecursion.len_succ (fun a _ => ind a) n

theorem len_mono (ind : R.Induction 1) {x y : D} (le : R.le x y) :
    R.le (R.len x) (R.len y) :=
  h.toPlainRecursion.len_mono (fun a _ => ind a) le

theorem models (hi : 1 ≤ i) (ind : R.Induction i) : R.Models i where
  discrete := h.discrete
  msp_iff := h.msp_iff
  half_iff := h.half_iff
  len_zero := h.len_zero
  len_one := h.len_one
  len_even := h.len_even
  len_odd := h.len_odd
  len_mono := h.len_mono (ind.weaken hi)
  ind := ind
end Recursion

theorem models_iff_recursion (hi : 1 ≤ i) :
    R.Models i ↔ R.Recursion ∧ R.Induction i :=
  ⟨fun H => ⟨⟨⟨H.discrete,H.half_iff,H.len_zero,H.len_even,H.len_odd⟩,H.msp_iff⟩,H.ind⟩,
    fun h => h.1.models hi h.2⟩
end SIT.FragBuss.Ops
