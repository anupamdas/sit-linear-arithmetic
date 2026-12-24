import SIT.FragRank
import SIT.FragTheory
import SIT.Functional

/-!
# Smash-free bounded arithmetic

We use ordinary induction, allowing parameters and arbitrary interleaving
of sharp binders. Both signs of each subformula are tracked. A sharp bound
must literally be a length term. The interpreting language also allows
unbounded quantifiers for theorem statements, never for induction matrices.
-/

namespace SIT.FragBuss
open Semantics FragRank

inductive Term where
  | var (x : Nat)
  | zero
  | one
  | succ (s : Term)
  | add (s t : Term)
  | mul (s t : Term)
  | len (s : Term)
  | half (s : Term)
  | msp (value bits : Term)
  deriving Repr, DecidableEq

def Term.omits (x : Nat) : Term → Bool
  | .var y => x != y
  | .zero | .one => true
  | .succ s | .len s | .half s => s.omits x
  | .add s t | .mul s t | .msp s t => s.omits x && t.omits x

def Term.sharp : Term → Bool
  | .len _ => true
  | _ => false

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
  deriving Repr, DecidableEq

namespace Formula
def bounded : Formula → Bool
  | .eq .. | .le .. => true
  | .imp a b | .iff a b => a.bounded && b.bounded
  | .neg a => a.bounded
  | .all .. | .ex .. => false
  | .ball x t a | .bex x t a => t.omits x && a.bounded

def rank : Formula → Ranks
  | .eq .. | .le .. => .atom
  | .imp a b => a.rank.arrow b.rank
  | .iff a b => a.rank.equiv b.rank
  | .neg a => a.rank.flip
  | .all _ a => a.rank.univ
  | .ex _ a => a.rank.someQ
  | .ball _ t a => if t.sharp then a.rank else a.rank.univ
  | .bex _ t a => if t.sharp then a.rank else a.rank.someQ

def test (i : Nat) (a : Formula) : Bool := a.bounded && decide (a.rank.pos ≤ i)
def piTest (i : Nat) (a : Formula) : Bool := a.bounded && decide (a.rank.neg ≤ i)

theorem test_iff {a : Formula} {i : Nat} :
    a.test i = true ↔ a.bounded = true ∧ a.rank.pos ≤ i := by simp [test]

theorem mono {a : Formula} {i j : Nat} (hi : i ≤ j) (ha : a.test i = true) :
    a.test j = true :=
  test_iff.mpr ⟨(test_iff.mp ha).1, Nat.le_trans (test_iff.mp ha).2 hi⟩

theorem pi_neg {a : Formula} {i : Nat} : a.piTest i = a.neg.test i := rfl

theorem sharp_all {x : Nat} {t : Term} {a : Formula} {i : Nat} (h : t.omits x = true) :
    (ball x (.len t) a).test i = a.test i := by
  simp [test,bounded,Term.omits,h,rank,Term.sharp]

theorem sharp_ex {x : Nat} {t : Term} {a : Formula} {i : Nat} (h : t.omits x = true) :
    (bex x (.len t) a).test i = a.test i := by
  simp [test,bounded,Term.omits,h,rank,Term.sharp]
end Formula

structure Ops (D : Type) extends Functional.Ops D where
  len : D → D
  half : D → D
  msp : D → D → D

namespace Ops
variable {D : Type} (R : Ops D)

def eval (σ : Val D) : Term → D
  | .var x => σ x
  | .zero => R.zero
  | .one => R.one
  | .succ t => R.succ (eval σ t)
  | .add s t => R.add (eval σ s) (eval σ t)
  | .mul s t => R.mul (eval σ s) (eval σ t)
  | .len s => R.len (eval σ s)
  | .half s => R.half (eval σ s)
  | .msp s t => R.msp (eval σ s) (eval σ t)

theorem eval_set (σ : Val D) (x : Nat) (v : D) (t : Term) (h : t.omits x = true) :
    R.eval (set σ x v) t = R.eval σ t := by
  induction t with
  | var y =>
    have xy : x ≠ y := by simpa [Term.omits] using h
    exact set_other (Ne.symm xy) _ _
  | zero | one => rfl
  | succ t ih | len t ih | half t ih => rw [eval,eval,ih h]
  | add s t is' it | mul s t is' it | msp s t is' it =>
    simp only [Term.omits,Bool.and_eq_true] at h
    simp only [eval,is' h.1,it h.2]

def sat (σ : Val D) : Formula → Prop
  | .eq s t => R.eval σ s = R.eval σ t
  | .le s t => R.le (R.eval σ s) (R.eval σ t)
  | .imp a b => sat σ a → sat σ b
  | .iff a b => sat σ a ↔ sat σ b
  | .neg a => ¬ sat σ a
  | .all x a => ∀ v, sat (set σ x v) a
  | .ex x a => ∃ v, sat (set σ x v) a
  | .ball x t a => ∀ v, R.le v (R.eval (set σ x v) t) → sat (set σ x v) a
  | .bex x t a => ∃ v, R.le v (R.eval (set σ x v) t) ∧ sat (set σ x v) a

def Induction (i : Nat) : Prop :=
  ∀ a : Formula, a.test i = true → ∀ (x : Nat) (σ : Val D),
    R.sat (set σ x R.zero) a →
    (∀ d, R.sat (set σ x d) a → R.sat (set σ x (R.succ d)) a) →
    ∀ d, R.sat (set σ x d) a

/-- The cut at bit y exists only as far as needed for x. The inputs
are x and y, and q is the result of dropping the low y bits of x.
The length relation is a parameter for the relational presentation. -/
def ShiftGraph (B : Functional.Ops D) (L : D → D → Prop) (x y q : D) : Prop :=
  ((∃ n, L x n ∧ B.le n y) ∧ q = B.zero) ∨
    ∃ u, B.le (B.succ u) x ∧ L u y ∧ L (B.succ u) (B.succ y) ∧
      B.le (B.mul q (B.succ u)) x ∧ ¬ B.le (B.mul (B.succ q) (B.succ u)) x

def Shift (x y q : D) := ShiftGraph R.toOps (fun a b => R.len a = b) x y q

def ShiftLaw := ∀ x y q, R.Shift x y q ↔ R.msp x y = q

/-- Discrete semiring presentation with the elementary binary arithmetic
    equations. There is no exponentiation or smash function. -/
structure Basic : Prop where
  discrete : R.Discrete
  msp_iff : R.ShiftLaw
  half_iff (x y : D) : x = R.half y ↔ R.add x x = y ∨ R.succ (R.add x x) = y
  len_zero : R.len R.zero = R.zero
  len_one : R.len R.one = R.one
  len_even (x : D) : x ≠ R.zero → R.len (R.add x x) = R.succ (R.len x)
  len_odd (x : D) : R.len (R.succ (R.add x x)) = R.succ (R.len x)
  len_mono {x y : D} : R.le x y → R.le (R.len x) (R.len y)

structure Models (i : Nat) : Prop extends R.Basic where
  ind : R.Induction i

variable {R} {i j : Nat}
theorem Induction.weaken (h : R.Induction j) (le : i ≤ j) : R.Induction i :=
  fun a ha => h a (Formula.mono le ha)
theorem Models.weaken (h : R.Models j) (le : i ≤ j) : R.Models i :=
  ⟨h.toBasic,h.ind.weaken le⟩
end Ops

def atom : Atom → Formula
  | .eq x y => .eq (.var x) (.var y)
  | .zero x => .eq (.var x) .zero
  | .succ x y => .eq (.succ (.var x)) (.var y)
  | .add x y z => .eq (.add (.var x) (.var y)) (.var z)
  | .mul x y z => .eq (.mul (.var x) (.var y)) (.var z)
  | .le x y => .le (.var x) (.var y)

def translate : Fm → Formula
  | .atom a => atom a
  | .hole i _ => nomatch i
  | .imp a b => .imp (translate a) (translate b)
  | .iff a b => .iff (translate a) (translate b)
  | .neg a => .neg (translate a)
  | .all x a => .all x (translate a)
  | .bd x y a => .ball x (.var y) (translate a)

theorem translate_rank (a : Fm) : (translate a).rank = ranks a := by
  induction a with
  | atom a => cases a <;> rfl
  | hole i => cases i
  | _ => simp_all [translate,Formula.rank,ranks,Term.sharp]

theorem translate_bounded (a : Fm) : (translate a).bounded = a.bounded := by
  induction a with
  | atom a => cases a <;> rfl
  | hole i => cases i
  | _ => simp_all [translate,Formula.bounded,Form.bounded,Term.omits]

theorem translate_test (a : Fm) (i : Nat) : (translate a).test i = FragRank.test i a := by
  rw [Formula.test,translate_bounded,translate_rank,FragRank.test]

theorem translate_sat {D : Type} (R : Ops D) (σ : Val D) (a : Fm) :
    R.sat σ (translate a) ↔ R.graphs.sat σ a := by
  induction a generalizing σ with
  | atom a => cases a <;> rfl
  | hole i => cases i
  | _ => simp_all [translate,Ops.sat,Str.sat,Ops.eval,Functional.Ops.graphs]

variable {D : Type} {R : Ops D} {i : Nat}

theorem Ops.Induction.graphs (h : R.Induction i) :
    FragCalc.Induction (FragRank.test i) R.graphs := by
  intro a ha _ hf σ
  have erase (u v : D) :
      R.graphs.sat (set (set σ 1 u) 0 v) a ↔ R.graphs.sat (set σ 0 v) a := by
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
  have ind := h (translate a) ((translate_test a i).trans ha) 0 σ
  simp only [translate_sat] at ind
  exact ind (start R.zero rfl) (fun d hd =>
    step d (by rintro z rfl; exact hd) (R.succ d) rfl)

theorem Ops.Induction.weak (h : R.Induction i) (hi : 1 ≤ i) : FragWord.Weak R.graphs :=
  fun a ha hf => h.graphs a (FragRank.of_prefix hi _ ha)
    (Form.bounded_wf (FragWord.prefix_bounded a ha)) hf

/-- A subtheory in the old relational signature. This is only the
    ordinary-variable-bound part of the functional theory. -/
def graphFragment (i : Nat) : FragModal.Theory where
  allowed := FragRank.test i
  axioms := Arithmetic.base
  wf := FragCalc.base_wf
  base _ h := h

theorem positive (hi : 1 ≤ i) : (graphFragment i).Positive := of_prefix hi

end SIT.FragBuss
