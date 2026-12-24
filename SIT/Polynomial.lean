import SIT.Numeral

/-!
# Graph of the polynomial bound

The exponent is a fixed external natural number.  Variable 3 is the
input and variable 7 is the output.  The construction reuses three
local variables for the running product, factor, and next product.

The existence theorem is an object-language Hilbert proof built out of
the totality axioms and equality.  Standard-model interpretation is
proved separately.
-/

namespace SIT.Polynomial

open Arithmetic Form
open Numeral (transfer)

/-- From the value of variable 3, compute its successor at variable 0. -/
def plusOne : Fm :=
  ex 1 (conj (ex 0 (conj (Form.eq 0 3) (atom (.succ 0 1)))) (Form.eq 0 1))

/-- Variable 1 holds the input plus two. -/
def factor : Fm := ex 0 (conj plusOne (atom (.succ 0 1)))

/-- Variable 2 holds variable 0 times the factor. -/
def product : Fm := ex 1 (conj factor (atom (.mul 0 1 2)))

/-- The current power resides in variable 0. -/
def power : Nat → Fm
  | 0 => Numeral.core 1
  | d + 1 => ex 2 (conj (ex 0 (conj (power d) product)) (Form.eq 0 2))

def bound (d : Nat) : Fm := ex 0 (conj (power d) (Form.eq 7 0))

theorem factor_wf : factor.WF := by
  simp [factor, plusOne, ex, conj, Form.eq, WF]

theorem product_wf : product.WF := by
  simp [product, ex, conj, WF, factor_wf]

theorem power_wf (d : Nat) : (power d).WF := by
  induction d with
  | zero => exact Numeral.core_wf _
  | succ d ih => simp [power, ex, conj, Form.eq, WF, ih, product_wf]

theorem wf (d : Nat) : (bound d).WF := by
  simp [bound, ex, conj, Form.eq, WF, power_wf]

theorem factor_fresh (i : Nat) (hi : i ≠ 3) (ho : i ≠ 1) : factor.Fresh i := by
  by_cases h : i = 0
  · simp [factor, ex, Fresh, h]
  · simp [factor, plusOne, ex, conj, Form.eq, Fresh, Atom.vars, hi, ho, h]

theorem product_fresh (i : Nat) (hi : i ≠ 3) (hx : i ≠ 0) (hy : i ≠ 2) :
    product.Fresh i := by
  by_cases h : i = 1
  · simp [product, ex, Fresh, h]
  · simp [product, ex, conj, Fresh, Atom.vars, factor_fresh i hi h, h, hx, hy]

theorem power_fresh (d i : Nat) (hi : i ≠ 3) (ho : i ≠ 0) : (power d).Fresh i := by
  induction d with
  | zero => exact Numeral.core_fresh _ ho
  | succ d ih =>
    by_cases h : i = 2
    · simp [power, ex, Fresh, h]
    · simp [power, ex, conj, Form.eq, Fresh, Atom.vars, product_fresh i hi ho h, h, ho, ih]

theorem fresh (d i : Nat) (hi : i ≠ 3) (ho : i ≠ 7) : (bound d).Fresh i := by
  by_cases h : i = 0
  · simp [bound, ex, Fresh, h]
  · simp [bound, ex, conj, Form.eq, Fresh, Atom.vars, power_fresh d i hi h, h, ho]

/-! ## Existence in the Hilbert calculus -/

theorem plusOne_total : Provable base (ex 0 plusOne) := by
  have eq03 : Provable base (ex 0 (Form.eq 0 3) : Fm) := .ax (.den 0 3 (by decide))
  have eq01 : Provable base (ex 0 (Form.eq 0 1) : Fm) := .ax (.den 0 1 (by decide))
  have hs := transfer (by trivial) (by trivial)
    (by simp [Fresh, Form.eq, Atom.vars]) eq03 Numeral.succ_exists
  exact transfer (by simp [ex, conj, Form.eq, WF]) (by trivial)
    (by simp [ex, Fresh]) hs eq01

theorem factor_total : Provable base (ex 1 factor) :=
  transfer (by simp [plusOne, ex, conj, Form.eq, WF]) (by trivial)
    (by simp [plusOne, ex, Fresh]) plusOne_total Numeral.succ_exists

theorem product_total : Provable base (ex 2 product) := by
  have mul : Provable base (ex 2 (atom (.mul 0 1 2)) : Fm) :=
    Numeral.from_base (by decide)
  exact transfer factor_wf (by trivial) (factor_fresh 2 (by decide) (by decide))
    factor_total mul

theorem power_total (d : Nat) : Provable base (ex 0 (power d)) := by
  induction d with
  | zero => exact Numeral.core_total 1
  | succ d ih =>
    have hs := transfer (power_wf d) product_wf (power_fresh d 2 (by decide) (by decide))
      ih product_total
    have eq02 : Provable base (ex 0 (Form.eq 0 2) : Fm) := .ax (.den 0 2 (by decide))
    exact transfer (by simp [ex, conj, WF, power_wf, product_wf]) (by trivial)
      (by simp [ex, Fresh]) hs eq02

theorem total (d : Nat) : Provable base (ex 7 (bound d)) := by
  have eq70 : Provable base (ex 7 (Form.eq 7 0) : Fm) := .ax (.den 7 0 (by decide))
  exact transfer (power_wf d) (by trivial) (power_fresh d 7 (by decide) (by decide))
    (power_total d) eq70

/-! ## Standard semantics -/

theorem factor_sat (σ : Val) : sat σ factor ↔ σ 1 = σ 3 + 2 := by
  simp [factor, plusOne, sat_ex, sat_conj, Form.eq, sat, atomSat, Arithmetic.set]
  omega

theorem product_sat (σ : Val) : sat σ product ↔ σ 2 = σ 0 * (σ 3 + 2) := by
  simp [product, factor_sat, sat_ex, sat_conj, sat, atomSat, Arithmetic.set, eq_comm]

theorem power_sat (d : Nat) (σ : Val) : sat σ (power d) ↔ σ 0 = (σ 3 + 2) ^ d := by
  induction d generalizing σ with
  | zero => simp [power, Numeral.core_sat]
  | succ d ih =>
    simp [power, product_sat, sat_ex, sat_conj, ih, Form.eq, sat, atomSat,
      Arithmetic.set, Nat.pow_succ]

theorem sat_iff (d : Nat) (σ : Val) : sat σ (bound d) ↔ σ 7 = (σ 3 + 2) ^ d := by
  simp [bound, power_sat, sat_ex, sat_conj, Form.eq, sat, atomSat, Arithmetic.set]

end SIT.Polynomial
