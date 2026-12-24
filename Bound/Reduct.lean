import Bound.Bounding

/-! # The reduct to functional IΔ₀

An auxiliary expansion by zero operations allows the same bounding proof
in both languages. These extra symbols do not occur in the IΔ₀ statement.
-/
namespace SIT.Parikh
open Semantics FragBuss
noncomputable section

variable {D : Type}

/-- Any small expansion with induction for every bounded matrix. -/
def full : Theory := fun R => SmallOps R ∧ Scheme R none false

theorem full_stable : Stable full where
  small h := h.1
  product F e := ⟨F.small fun j => (e j).1,F.scheme fun j => (e j).2⟩
  initial h U e := ⟨⟨discrete_domain U h.1.disc,fun x => h.1.len x.val,
    fun x => h.1.half x.val,fun x y => h.1.msp x.val y.val⟩,scheme_domain U e h.1 h.2⟩

def expand (R : Functional.Ops D) : Ops D :=
  ⟨R,fun _ => R.zero,fun _ => R.zero,fun _ _ => R.zero⟩

def lowerTerm : Term → Functional.Term
  | .var x => .var x
  | .zero => .zero
  | .one => .one
  | .succ s => .succ (lowerTerm s)
  | .add s t => .add (lowerTerm s) (lowerTerm t)
  | .mul s t => .mul (lowerTerm s) (lowerTerm t)
  | .len _ | .half _ | .msp .. => .zero

def lower : Formula → Functional.Formula
  | .eq x y => .eq (lowerTerm x) (lowerTerm y)
  | .le x y => .le (lowerTerm x) (lowerTerm y)
  | .neg a => .neg (lower a)
  | .imp a b => .imp (lower a) (lower b)
  | .iff a b => .iff (lower a) (lower b)
  | .all x a => .all x (lower a)
  | .ex x a => .ex x (lower a)
  | .ball x t a => .ball x (lowerTerm t) (lower a)
  | .bex x t a => .bex x (lowerTerm t) (lower a)

theorem lowerTerm_fresh (t : Term) (i : ℕ) (h : t.omits i = true) :
    (lowerTerm t).omits i = true := by
  induction t with
  | var | zero | one => exact h
  | len | half | msp => rfl
  | succ t ih => exact ih h
  | add s t v w | mul s t v w =>
    simp only [Term.omits,Bool.and_eq_true] at h
    exact (Bool.and_eq_true ..).mpr ⟨v h.1,w h.2⟩

theorem lower_bounded {a : Formula} (h : a.bounded = true) : (lower a).bounded = true := by
  induction a with
  | eq | le => rfl
  | all | ex => contradiction
  | neg a ih => exact ih h
  | imp a b v w | iff a b v w =>
    simp only [Formula.bounded,Bool.and_eq_true] at h
    exact (Bool.and_eq_true ..).mpr ⟨v h.1,w h.2⟩
  | ball i t a ih | bex i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at h
    exact (Bool.and_eq_true ..).mpr ⟨lowerTerm_fresh _ _ h.1,ih h.2⟩

theorem lower_eval (R : Functional.Ops D) (t : Term) (σ : Val D) :
    (expand R).eval σ t = R.eval σ (lowerTerm t) := by
  induction t <;> simp only [Ops.eval,Functional.Ops.eval,lowerTerm, *] <;> rfl

theorem lower_sat (R : Functional.Ops D) (a : Formula) (σ : Val D) :
    (expand R).sat σ a ↔ R.sat σ (lower a) := by
  induction a generalizing σ <;>
    simp only [Ops.sat,Functional.Ops.sat,lower,lower_eval, *] <;> rfl

theorem expand_full {R : Functional.Ops D} (h : R.Discrete) (g : R.Induction) : full (expand R) := by
  refine ⟨⟨h,h.least,h.least,fun x _ => h.least x⟩,?_⟩
  intro a t i σ
  simp only [lower_sat]
  exact g _ (lower_bounded t.1) i σ

def raiseTerm : Functional.Term → Term
  | .var x => .var x
  | .zero => .zero
  | .one => .one
  | .succ s => .succ (raiseTerm s)
  | .add s t => .add (raiseTerm s) (raiseTerm t)
  | .mul s t => .mul (raiseTerm s) (raiseTerm t)

def raise : Functional.Formula → Formula
  | .eq x y => .eq (raiseTerm x) (raiseTerm y)
  | .le x y => .le (raiseTerm x) (raiseTerm y)
  | .neg a => .neg (raise a)
  | .imp a b => .imp (raise a) (raise b)
  | .iff a b => .iff (raise a) (raise b)
  | .all x a => .all x (raise a)
  | .ex x a => .ex x (raise a)
  | .ball x t a => .ball x (raiseTerm t) (raise a)
  | .bex x t a => .bex x (raiseTerm t) (raise a)

theorem raise_fresh (t : Functional.Term) (i : ℕ) :
    (raiseTerm t).omits i = t.omits i := by
  induction t <;> simp only [raiseTerm,Term.omits,Functional.Term.omits, *]

theorem raise_bounded (a : Functional.Formula) : (raise a).bounded = a.bounded := by
  induction a <;> simp only [raise,Formula.bounded,Functional.Formula.bounded,raise_fresh, *]

theorem raise_eval (R : Ops D) (t : Functional.Term) (σ : Val D) :
    R.eval σ (raiseTerm t) = R.toOps.eval σ t := by
  induction t <;> simp only [Ops.eval,Functional.Ops.eval,raiseTerm, *]

theorem raise_sat (R : Ops D) (a : Functional.Formula) (σ : Val D) :
    R.sat σ (raise a) ↔ R.toOps.sat σ a := by
  induction a generalizing σ <;>
    simp only [Ops.sat,Functional.Ops.sat,raise,raise_eval, *]

theorem reduct_ind {R : Ops D} (h : full R) : R.toOps.Induction := by
  intro a b i σ
  have t := h.2 (raise a) (allowed_none.mpr ((raise_bounded a).trans b)) i σ
  simp only [raise_sat] at t
  exact t

end
end SIT.Parikh
