import SIT.Bounded
import SIT.HeaderCert
import SIT.Slots

/-!
# A bounded formula for a diagonal computation certificate

Variables 4, i and 6 contain the input, output and certificate bound.
Variables 10–14 hold the radix, upper place and three tables. The
current row is read into 15–18 and its successor place into 19.
-/

namespace SIT.HeaderDSL
open DSL Header

/-- Hexadecimal constants, always recursing in the left operand. This
    avoids writing the large fixed coefficients as unary numerals. -/
private def digits (n : Nat) : Tm :=
  if n < 16 then .lit n else
    .add (.mul (digits (n / 16)) (.lit 16)) (.lit (n % 16))
termination_by n
decreasing_by omega

private theorem digits_eval (τ : Arithmetic.Val) (n : Nat) :
    (digits n).eval τ = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · rfl
    · simp only [Tm.eval, ih (n / 16) (by omega)]
      omega

private theorem digits_vars (n : Nat) : (digits n).vars = [] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits]
    split
    · rfl
    · simp [Tm.vars, ih (n / 16) (by omega)]

private def updateR : Tm :=
  .add (digits rA) (.mul (digits rB) (.add (.var 17) (.mul (.var 18) (digits rC))))

private def updateT : Tm :=
  .mul (digits rB) (.mul (.var 18) (digits tC))

private def output : Tm :=
  .add (digits fA) (.mul (digits fB)
    (.add (.var 17) (.mul (.var 18) (.add (digits fC) (.mul (digits fD) (.var 4))))))

private theorem updateR_eval (τ : Arithmetic.Val) :
    updateR.eval τ = R (τ 17) (τ 18) := by
  simp only [updateR, R, Tm.eval, digits_eval]

private theorem updateT_eval (τ : Arithmetic.Val) :
    updateT.eval τ = T (τ 18) := by
  simp only [updateT, T, Tm.eval, digits_eval]

private theorem output_eval (τ : Arithmetic.Val) :
    output.eval τ = F (τ 4) (τ 17) (τ 18) := by
  simp only [output, F, Tm.eval, digits_eval]

private def row (p k u v : Tm) : B :=
  .conj (Slots.slot 10 12 p k)
    (.conj (Slots.slot 10 13 p u) (Slots.slot 10 14 p v))

private def initial : B := row (.lit 1) (.lit 0) (digits r0) (digits t0)
private def current : B := row (.var 15) (.var 16) (.var 17) (.var 18)
private def following : B := row (.var 19) (.add (.var 16) (.lit 1)) updateR updateT

private def advance : B :=
  .ex 19 11 (.conj (.eq (.var 19) (.mul (.var 10) (.var 15)))
    (.conj (Slots.mark 10 11 19) following))

private def nextRow (i : Nat) : B :=
  .conj (.imp (.eq (.var 16) (.var 4)) (.eq (.var i) output))
    (.imp (.le (.add (.var 16) (.lit 1)) (.var 4)) advance)

private def rows (i : Nat) : B :=
  .all 15 11 (.all 16 10 (.all 17 10 (.all 18 10
    (.imp (Slots.mark 10 11 15) (.imp current (nextRow i))))))

def formula (i : Nat) : B :=
  .ex 10 6 (.ex 11 6 (.ex 12 6 (.ex 13 6 (.ex 14 6
    (.conj (.le (.lit 2) (.var 10)) (.conj (.le (.lit 1) (.var 11))
      (.conj initial (rows i))))))))

private theorem row_eval (τ : Arithmetic.Val) (p k u v : Tm)
    (hp : ∀ j ∈ p.vars, j < 50) (hk : ∀ j ∈ k.vars, j < 50)
    (hu : ∀ j ∈ u.vars, j < 50) (hv : ∀ j ∈ v.vars, j < 50) :
    (row p k u v).eval τ ↔ Row (τ 10) (τ 12) (τ 13) (τ 14)
      (p.eval τ) (k.eval τ) (u.eval τ) (v.eval τ) := by
  unfold row Row
  simp only [B.eval]
  exact and_congr (Slots.slot_eval τ (by decide) (by decide) hp hk)
    (and_congr (Slots.slot_eval τ (by decide) (by decide) hp hu)
      (Slots.slot_eval τ (by decide) (by decide) hp hv))

private theorem initial_eval (τ : Arithmetic.Val) :
    initial.eval τ ↔ Row (τ 10) (τ 12) (τ 13) (τ 14) 1 0 r0 t0 := by
  have h := row_eval τ (.lit 1) (.lit 0) (digits r0) (digits t0)
    (by simp [Tm.vars]) (by simp [Tm.vars]) (by simp [digits_vars]) (by simp [digits_vars])
  simpa only [Tm.eval, digits_eval] using h

private theorem current_eval (τ : Arithmetic.Val) :
    current.eval τ ↔ Row (τ 10) (τ 12) (τ 13) (τ 14) (τ 15) (τ 16) (τ 17) (τ 18) :=
  row_eval τ (.var 15) (.var 16) (.var 17) (.var 18)
    (by simp [Tm.vars]) (by simp [Tm.vars]) (by simp [Tm.vars]) (by simp [Tm.vars])

private theorem following_eval (τ : Arithmetic.Val) :
    following.eval τ ↔ Row (τ 10) (τ 12) (τ 13) (τ 14) (τ 19)
      (τ 16 + 1) (R (τ 17) (τ 18)) (T (τ 18)) := by
  have h := row_eval τ (.var 19) (.add (.var 16) (.lit 1)) updateR updateT
    (by simp [Tm.vars]) (by simp [Tm.vars])
    (by simp [updateR, Tm.vars, digits_vars]) (by simp [updateT, Tm.vars, digits_vars])
  simpa only [Tm.eval, updateR_eval, updateT_eval] using h

private theorem mark_eval (τ : Arithmetic.Val) (p : Nat) (hp : p < 50) :
    (Slots.mark 10 11 p).eval τ ↔ Mark (τ 10) (τ 11) (τ p) :=
  Slots.mark_eval τ (by decide) (by decide) hp

private theorem advance_eval (τ : Arithmetic.Val) :
    advance.eval τ ↔ ∃ q ≤ τ 11, q = τ 10 * τ 15 ∧ Mark (τ 10) (τ 11) q ∧
      Row (τ 10) (τ 12) (τ 13) (τ 14) q (τ 16 + 1)
        (R (τ 17) (τ 18)) (T (τ 18)) := by
  simp [advance, B.eval, Tm.eval, mark_eval, following_eval, Arithmetic.set]

private theorem next_eval (i : Nat) (τ : Arithmetic.Val) :
    (nextRow i).eval τ ↔ Next (τ 4) (τ i) (τ 10) (τ 11) (τ 12) (τ 13) (τ 14)
      (τ 15) (τ 16) (τ 17) (τ 18) := by
  simp only [nextRow, B.eval, Tm.eval, output_eval, advance_eval, Next] <;> exact Iff.rfl

private theorem rows_eval (i : Nat) (hi : i = 2 ∨ i = 8) (τ : Arithmetic.Val) :
    (rows i).eval τ ↔ ∀ p ≤ τ 11, ∀ k ≤ τ 10, ∀ u ≤ τ 10, ∀ v ≤ τ 10,
      Mark (τ 10) (τ 11) p → Row (τ 10) (τ 12) (τ 13) (τ 14) p k u v →
        Next (τ 4) (τ i) (τ 10) (τ 11) (τ 12) (τ 13) (τ 14) p k u v := by
  rcases hi with rfl | rfl <;>
    simp [rows, B.eval, mark_eval, current_eval, next_eval, Arithmetic.set]

theorem eval (i : Nat) (hi : i = 2 ∨ i = 8) (τ : Arithmetic.Val) :
    (formula i).eval τ ↔ SIT.Header.Cert (τ 4) (τ i) (τ 6) := by
  have h := rows_eval i hi
  rcases hi with rfl | rfl <;>
    simp [formula, B.eval, Tm.eval, initial_eval, h, Cert, Arithmetic.set] <;> exact Iff.rfl

private theorem below (i : Nat) (hi : i = 2 ∨ i = 8) :
    (formula i).vars.all (fun j => j == 4 || j == i || j == 6) = true := by
  simp only [formula, rows, nextRow, advance, current, following, initial,
    row, Slots.mark, Slots.slot, B.vars, output, updateR, updateT, Tm.vars, digits_vars]
  rcases hi with rfl | rfl <;> decide

theorem vars (i : Nat) (hi : i = 2 ∨ i = 8) :
    ∀ j ∈ (formula i).vars, j = 4 ∨ j = i ∨ j = 6 := by
  intro j hj
  simpa [or_assoc] using List.all_eq_true.mp (below i hi) j hj

end SIT.HeaderDSL
