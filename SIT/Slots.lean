import SIT.Bounded
import SIT.Header

/-!
# Bounded formulas for the positions and digits of a register table

Inputs use variables below 50. Variables 50 and 51 are local to the
bounded searches for factors, quotients and remainders. No exponentiation,
subtraction or division occurs in the formulas themselves.
-/

namespace SIT.Slots
open DSL

def mark (h e p : Nat) : B :=
  .conj (.ex 50 e (.eq (.var e) (.mul (.var p) (.var 50))))
    (.ex 50 p (.eq (.add (.var p) (.var 50))
      (.add (.lit 1) (.mul (.var h) (.var 50)))))

def slot (h table : Nat) (p d : Tm) : B :=
  .conj (.neg (.le (.var h) d))
    (.ex 50 table (.ex 51 table
      (.conj (.neg (.le p (.var 51)))
        (.eq (.var table)
          (.add (.mul (.add (.mul (.var h) (.var 50)) d) p) (.var 51))))))

private theorem factor (e p : Nat) : (∃ q ≤ e, e = p * q) ↔ p ∣ e := by
  constructor
  · rintro ⟨q, _, hq⟩
    exact ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    by_cases hp : p = 0
    · exact ⟨0, Nat.zero_le _, by simp [hp]⟩
    exact ⟨q, Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hp), rfl⟩

/-- The bound u ≤ p also handles the degenerate cases h = 0 and h = 1. -/
private theorem remainder (h p : Nat) :
    (∃ u ≤ p, p + u = 1 + h * u) ↔ ∃ u, p = 1 + (h - 1) * u := by
  cases h with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_sub, Nat.add_zero, exists_const]
    constructor
    · rintro ⟨u, hu, e⟩
      omega
    · intro hp
      exact ⟨0, Nat.zero_le _, by omega⟩
  | succ k =>
    simp only [Nat.succ_mul, Nat.succ_sub_one, ← Nat.add_assoc, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨u, _, hu⟩
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      by_cases hk : k = 0
      · exact ⟨0, Nat.zero_le _, by simp [hk]⟩
      have hu := Nat.le_mul_of_pos_left u (Nat.pos_of_ne_zero hk)
      exact ⟨u, by omega, rfl⟩

theorem mark_eval (τ : Nat → Nat) {h e p : Nat} (hh : h < 50) (he : e < 50)
    (hp : p < 50) : (mark h e p).eval τ ↔ Header.Mark (τ h) (τ e) (τ p) := by
  have eh : h ≠ 50 := Nat.ne_of_lt hh
  have ee : e ≠ 50 := Nat.ne_of_lt he
  have ep : p ≠ 50 := Nat.ne_of_lt hp
  simp only [mark, B.eval, Tm.eval, Arithmetic.set_self, Arithmetic.set_other ee,
    Arithmetic.set_other eh, Arithmetic.set_other ep, Ne.symm ee, Ne.symm ep,
    Ne, not_false_eq_true, true_and, factor, remainder, Header.Mark]

theorem eval_set (a : Tm) (ha : ∀ i ∈ a.vars, i < 50) (τ : Nat → Nat)
    {j : Nat} (hj : 50 ≤ j) (n : Nat) :
    a.eval (Arithmetic.set τ j n) = a.eval τ := by
  induction a with
  | var i =>
    exact Arithmetic.set_other (Nat.ne_of_lt (Nat.lt_of_lt_of_le (ha i (by simp [Tm.vars])) hj)) τ n
  | lit _ => rfl
  | add a b ia ib | mul a b ia ib =>
    have ea := ia (fun i hi => ha i (List.mem_append_left _ hi))
    have eb := ib (fun i hi => ha i (List.mem_append_right _ hi))
    simp only [Tm.eval, ea, eb]

theorem slot_eval (τ : Nat → Nat) {h table : Nat} {p d : Tm} (hh : h < 50)
    (ht : table < 50) (hp : ∀ i ∈ p.vars, i < 50) (hd : ∀ i ∈ d.vars, i < 50) :
    (slot h table p d).eval τ ↔ Header.Slot (τ h) (τ table) (p.eval τ) (d.eval τ) := by
  have eh : h ≠ 50 := Nat.ne_of_lt hh
  have eh' : h ≠ 51 := by omega
  have et : table ≠ 50 := Nat.ne_of_lt ht
  have et' : table ≠ 51 := by omega
  simp only [slot, B.eval, Tm.eval, Header.Slot, Nat.not_le,
    Arithmetic.set_self, Arithmetic.set_other et, Arithmetic.set_other et',
    Arithmetic.set_other eh, Arithmetic.set_other eh',
    Arithmetic.set_other (by decide : 50 ≠ 51),
    Ne.symm et, Ne.symm et', Ne, not_false_eq_true, true_and,
    eval_set d hd _ (by decide : 50 ≤ 51), eval_set d hd _ (by decide : 50 ≤ 50),
    eval_set p hp _ (by decide : 50 ≤ 51), eval_set p hp _ (by decide : 50 ≤ 50)]

theorem mark_vars {i h e p : Nat} (hi : i ∈ (mark h e p).vars) :
    i = h ∨ i = e ∨ i = p := by
  simp [mark, B.vars, Tm.vars, List.mem_filter] at hi
  omega

theorem slot_vars {i h table : Nat} {p d : Tm} (hi : i ∈ (slot h table p d).vars) :
    i = h ∨ i = table ∨ i ∈ p.vars ∨ i ∈ d.vars := by
  simp [slot, B.vars, Tm.vars, List.mem_filter] at hi
  apply Classical.byContradiction
  intro hn
  simp only [not_or] at hn
  simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2] at hi
  omega

end SIT.Slots
