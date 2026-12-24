import Blocks.Halving

/-!
# The actual length formula over the basic operations

A model of polynomial induction is not assumed to be a model of
successor induction. Read the original formulas directly using the
operations, without assuming that the substructure has induction.
-/
namespace Blocks.Geometric
open SIT SIT.FragBuss SIT.FragLengthGraph SIT.Semantics SIT.Form

variable {D : Type} (R : Ops D)

def Power (p : D) :=
  p ≠ R.zero ∧ ∀ a, (∃ b, R.mul a b = p) → a = R.one ∨ ∃ u, R.add u u = a

def Marked (m p : D) :=
  ∃ q r, R.add (R.mul q (R.add p p)) r = m ∧ ¬ R.le (R.add p p) r ∧ R.le p r

def Value (t p j : D) :=
  ∃ q r, R.add (R.mul (R.add (R.mul q p) j) p) r = t ∧ ¬ R.le p r ∧ ¬ R.le p j

def Step (p a q b : D) :=
  (p = R.mul q q ∧ a = R.add b b) ∨
    (p = R.add (R.mul q q) (R.mul q q) ∧ a = R.succ (R.add b b))

def Valid (m t : D) :=
  ∀ p, Power R p → Marked R m p →
    ∃ a, Value R t p a ∧ ((p = R.one ∧ a = R.zero) ∨
      ∃ q b, Power R q ∧ ¬ R.le p q ∧ Marked R m q ∧ Value R t q b ∧ Step R p a q b)

def Evidence (j p : D) :=
  ∃ m t, Power R p ∧ Marked R m p ∧ Value R t p j ∧ Valid R m t

def Spec (x j : D) :=
  ∃ p, ¬ R.le p x ∧ R.le p (R.succ (R.add x x)) ∧ Evidence R j p

variable {R} (h : R.Basic)

private theorem either_sat (M : Str D) (σ : Val D) (a b : Fm) :
    M.sat σ (either a b) ↔ M.sat σ a ∨ M.sat σ b := by
  by_cases u : M.sat σ a <;> simp [either,Str.sat,u]

include h in
theorem power_read (σ : Val D) (p : Nat) (hp : p ≤ 10) :
    R.graphs.sat σ (powF p) ↔ Power R (σ p) := by
  simp [powF,Str.sat,Str.sat_ex,Str.sat_conj,either_sat,Str.atomic,Functional.Ops.graphs,
    Semantics.set,show p ≠ 11 by omega,show p ≠ 12 by omega,Power,h.discrete.succ_zero,eq_comm]

theorem mark_read (σ : Val D) (p : Nat) (hp : p ≤ 10) :
    R.graphs.sat σ (markF p) ↔ Marked R (σ 5) (σ p) := by
  simp [Marked,markF,Str.sat,Str.sat_ex,Str.sat_conj,Str.atomic,Functional.Ops.graphs,
    Semantics.set,show p ≠ 11 by omega,show p ≠ 12 by omega,show p ≠ 13 by omega,
    show p ≠ 14 by omega]

theorem value_read (σ : Val D) (p j : Nat) (hp : p ≤ 10) (hj : j ≤ 10) :
    R.graphs.sat σ (fieldF p j) ↔ Value R (σ 6) (σ p) (σ j) := by
  simp [fieldF,Value,Str.sat,Str.sat_ex,Str.sat_conj,Str.atomic,Functional.Ops.graphs,
    Semantics.set,show p ≠ 11 by omega,show p ≠ 12 by omega,show p ≠ 13 by omega,
    show p ≠ 14 by omega,show p ≠ 15 by omega,show j ≠ 11 by omega,show j ≠ 12 by omega,
    show j ≠ 13 by omega,show j ≠ 14 by omega,show j ≠ 15 by omega]

theorem step_read (σ : Val D) :
    R.graphs.sat σ linkF ↔ Step R (σ 7) (σ 8) (σ 9) (σ 10) := by
  simp [Step,linkF,Str.sat,either_sat,Str.sat_ex,Str.sat_conj,Str.atomic,Functional.Ops.graphs,
    Semantics.set,Functional.Ops.succ,eq_comm]

include h

theorem valid_read (σ : Val D) :
    R.graphs.sat σ goodF ↔ Valid R (σ 5) (σ 6) := by
  simp only [goodF,Valid,Str.sat,Str.sat_ex,Str.sat_conj,either_sat,
    power_read h _ 7 (by decide),power_read h _ 9 (by decide),mark_read _ 7 (by decide),
    mark_read _ 9 (by decide),value_read _ 7 8 (by decide) (by decide),
    value_read _ 9 10 (by decide) (by decide),step_read]
  simp [oneF,Str.sat_ex,Str.sat_conj,Str.sat,Str.atomic,Functional.Ops.graphs,
    Semantics.set,h.discrete.succ_zero,eq_comm]

theorem evidence_read (σ : Val D) :
    R.graphs.sat σ certF ↔ Evidence R (σ 3) (σ 4) := by
  simp only [certF,Evidence,Str.sat_ex,Str.sat_conj,power_read h _ 4 (by decide),
    mark_read _ 4 (by decide),value_read _ 4 3 (by decide) (by decide),valid_read h]
  simp [Semantics.set]

theorem spec_read (σ : Val D) :
    R.graphs.sat σ lengthF ↔ Spec R (σ 2) (σ 3) := by
  simp only [lengthF,Str.sat_ex,Str.sat_conj,evidence_read h]
  simp [Spec,Str.sat,Str.atomic,Functional.Ops.graphs,Semantics.set]

end Blocks.Geometric

