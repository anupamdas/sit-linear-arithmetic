import SIT.FragBuss
import SIT.FragLengthPower

/-!
# Recovering the original word arithmetic from smash-free structures

The selected ring operations agree with the supplied functional operations.
The proof of existence of length jumps uses only induction at rank zero.
-/

namespace SIT.FragBuss.Ops.Models
open Semantics FragLength
variable {D : Type} {R : Ops D} {i : Nat} (h : R.Models i)

noncomputable def ring : RingOps R.graphs := by
  letI : Nonempty D := ⟨R.zero⟩
  exact ringOps h.discrete.models

@[simp] theorem emb_zero : h.ring.emb 0 = R.zero :=
  (h.ring.zero _).mpr rfl

@[simp] theorem emb_one : h.ring.emb 1 = R.one := by
  have he : R.succ (h.ring.emb 0) = h.ring.emb 1 := (h.ring.succ 0 _).mpr rfl
  rw [← he,h.emb_zero,h.discrete.succ_zero]

@[simp] theorem add_eq (x y : D) : h.ring.addFn x y = R.add x y :=
  (h.ring.add_iff _ _ _).mp rfl

@[simp] theorem mul_eq (x y : D) : h.ring.mulFn x y = R.mul x y :=
  (h.ring.mul_iff _ _ _).mp rfl

def lenOps : Len h.ring where
  len := R.len
  zero := by rw [h.emb_zero,h.len_zero]
  one := by rw [h.emb_one,h.len_one]
  even := by
    intro x hx
    rw [h.emb_zero] at hx
    rw [h.ring.two_mul,h.add_eq,h.add_eq,h.emb_one]
    exact h.len_even x hx
  odd := by
    intro x
    rw [h.ring.two_mul,h.add_eq,h.add_eq,h.add_eq,h.emb_one]
    exact h.len_odd _
  mono := h.len_mono

@[simp] theorem len_eq (x : D) : h.lenOps.len x = R.len x := rfl

theorem ind_iff (a : Formula) (ha : a.test i = true) (σ : Val D) {P : D → Prop}
    (defP : ∀ x, R.sat (set σ 0 x) a ↔ P x) : Ind h.ring P := by
  intro start step x
  rw [h.emb_zero] at start
  apply (defP _).mp
  apply h.ind a ha 0 σ ((defP _).mpr start) _ x
  intro y hy
  apply (defP _).mpr
  have r := step y ((defP _).mp hy)
  rw [h.add_eq,h.emb_one] at r
  exact r

theorem open_length : h.lenOps.Open := by
  intro j
  exact h.ind_iff (.le (.len (.var 0)) (.var 1)) (Formula.mono (Nat.zero_le _) (by decide))
    (fun _ => j) (P := fun z => R.le (R.len z) j) (fun _ => Iff.rfl)

theorem bit_power {j x : D} (le : R.le j (R.len x)) :
    ∃ p, R.le p (R.succ (R.add x x)) ∧ h.lenOps.Jump j p ∧
      ∀ q, h.lenOps.Jump j q → q = p := by
  have e := h.lenOps.jump_total h.open_length (x := x) (j := j) le
  rw [h.ring.two_mul,h.add_eq,h.add_eq,h.emb_one] at e
  exact e

end SIT.FragBuss.Ops.Models
