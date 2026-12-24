import SIT.Discrete
import SIT.Validity

/-!
# Functional arithmetic and the graph language

Here variables range over a structure with actual arithmetic operations.
Bounds may be arbitrary terms that omit the quantified variable. The
induction scheme allows parameters and any choice of induction variable.
Replacing each graph atom by its defining equation preserves satisfaction
and takes bounded formulas to bounded formulas.
-/

namespace SIT.Functional

open Semantics

inductive Term where
  | var (x : Nat)
  | zero
  | one
  | succ (s : Term)
  | add (s t : Term)
  | mul (s t : Term)
  deriving DecidableEq, Repr

def Term.omits (x : Nat) : Term → Bool
  | .var y => x != y
  | .zero | .one => true
  | .succ s => s.omits x
  | .add s t | .mul s t => s.omits x && t.omits x

inductive Formula where
  | eq (s t : Term)
  | le (s t : Term)
  | imp (a b : Formula)
  | neg (a : Formula)
  | iff (a b : Formula)
  | all (x : Nat) (a : Formula)
  | ex (x : Nat) (a : Formula)
  | ball (x : Nat) (t : Term) (a : Formula)
  | bex (x : Nat) (t : Term) (a : Formula)
  deriving DecidableEq, Repr

/-- The syntactic test for a Δ₀ formula. -/
def Formula.bounded : Formula → Bool
  | .eq .. | .le .. => true
  | .imp a b | .iff a b => a.bounded && b.bounded
  | .neg a => a.bounded
  | .all .. | .ex .. => false
  | .ball x t a | .bex x t a => t.omits x && a.bounded

variable {D : Type}

namespace Ops

variable (R : Ops D)

def eval (σ : Val D) : Term → D
  | .var x => σ x
  | .zero => R.zero
  | .one => R.one
  | .succ t => R.succ (eval σ t)
  | .add s t => R.add (eval σ s) (eval σ t)
  | .mul s t => R.mul (eval σ s) (eval σ t)

theorem eval_set (σ : Val D) (x : Nat) (d : D) (t : Term) (h : t.omits x = true) :
    R.eval (set σ x d) t = R.eval σ t := by
  induction t with
  | var y =>
    have hxy : x ≠ y := by simpa [Term.omits] using h
    exact set_other (Ne.symm hxy) _ _
  | zero | one => rfl
  | succ t ih => rw [eval, eval, ih h]
  | add s t ih₁ ih₂ | mul s t ih₁ ih₂ =>
    simp only [Term.omits, Bool.and_eq_true] at h
    simp only [eval, ih₁ h.1, ih₂ h.2]

/-- Quantifier guards are evaluated in their scope, as in the usual
expansion into unbounded quantifiers. For a legal bound, `eval_set`
identifies the guard term's value with its original value. -/
def sat (σ : Val D) : Formula → Prop
  | .eq s t => R.eval σ s = R.eval σ t
  | .le s t => R.le (R.eval σ s) (R.eval σ t)
  | .imp a b => sat σ a → sat σ b
  | .neg a => ¬ sat σ a
  | .iff a b => sat σ a ↔ sat σ b
  | .all x a => ∀ d, sat (set σ x d) a
  | .ex x a => ∃ d, sat (set σ x d) a
  | .ball x t a => ∀ d, R.le d (R.eval (set σ x d) t) → sat (set σ x d) a
  | .bex x t a => ∃ d, R.le d (R.eval (set σ x d) t) ∧ sat (set σ x d) a

/-- The full functional-language scheme of bounded induction. -/
def Induction : Prop :=
  ∀ a : Formula, a.bounded = true → ∀ (x : Nat) (σ : Val D),
    R.sat (set σ x R.zero) a →
    (∀ d, R.sat (set σ x d) a → R.sat (set σ x (R.succ d)) a) →
    ∀ d, R.sat (set σ x d) a

end Ops

def translateAtom : Atom → Formula
  | .eq x y => .eq (.var x) (.var y)
  | .zero x => .eq (.var x) .zero
  | .succ x y => .eq (.succ (.var x)) (.var y)
  | .add x y z => .eq (.add (.var x) (.var y)) (.var z)
  | .mul x y z => .eq (.mul (.var x) (.var y)) (.var z)
  | .le x y => .le (.var x) (.var y)

def translate : SIT.Fm → Formula
  | .atom a => translateAtom a
  | .hole i _ => nomatch i
  | .imp a b => .imp (translate a) (translate b)
  | .neg a => .neg (translate a)
  | .iff a b => .iff (translate a) (translate b)
  | .all x a => .all x (translate a)
  | .bd x y a => .ball x (.var y) (translate a)

theorem translate_bounded (a : SIT.Fm) : (translate a).bounded = a.bounded := by
  induction a with
  | hole i => cases i
  | atom a => cases a <;> rfl
  | _ => simp_all [translate, Formula.bounded, Form.bounded, Term.omits]

theorem translate_sat (R : Ops D) (σ : Val D) (a : SIT.Fm) :
    R.sat σ (translate a) ↔ R.graphs.sat σ a := by
  induction a generalizing σ with
  | hole i => cases i
  | atom a => cases a <;> rfl
  | _ => simp_all [translate, Ops.sat, Str.sat, Ops.eval, Ops.graphs]

/-- The functional induction scheme supplies the Hilbert induction axioms
for the corresponding relational structure. The reserved name 1 is absent
from the matrix, so the assignment used at the step can be restored. -/
theorem Ops.Induction.graphs {R : Ops D} (h : R.Induction) : R.graphs.Induction := by
  intro a hb hf σ
  have erase (i j : D) :
      R.graphs.sat (set (set σ 1 i) 0 j) a ↔ R.graphs.sat (set σ 0 j) a := by
    apply R.graphs.sat_free
    intro k hk
    have hne : k ≠ 1 := by
      intro he
      subst k
      exact hk (Form.fresh_of_not_mem_vars hf)
    simp only [Semantics.set, if_neg hne]
  simp only [Form.inductionAx, Form.eq, Str.sat, Str.sat_conj, Str.atomic,
    set_self, set_other (by decide : 1 ≠ 0), erase]
  rintro ⟨start, step⟩
  have ind := h (translate a) ((translate_bounded a).trans hb) 0 σ
  simp only [translate_sat] at ind
  exact ind (start R.zero rfl) (fun d hd =>
    step d (by rintro i rfl; exact hd) (R.succ d) rfl)

end SIT.Functional
