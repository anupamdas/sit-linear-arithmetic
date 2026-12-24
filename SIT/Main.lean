import SIT.Iteration
import SIT.Polynomial
import SIT.Separation

/-!
# What is left of the internal proof

The guard and the quantifier on the output witness are constructed here.
The missing input is a concrete arithmetic matrix for partial replay, with
three Hilbert proofs for that matrix, and the arithmetization facts for
the two formulas in the presentation.
-/
namespace SIT
open Reduction Arithmetic Iteration Form Transport Words

namespace Reduction.Presentation
variable (s : Presentation)

def guard (d : Nat) : Fm := conj (s.input s.G) (Polynomial.bound d)

theorem inputWF (a : Fm) : (s.input a).WF := ⟨Numeral.wf _ _,s.checkWF⟩

theorem inputFresh (a : Fm) (i : Nat) (h : i ≠ 2) (k : i ≠ 3) :
    (s.input a).Fresh i := ⟨Numeral.fresh _ h, s.checkFresh _ h k⟩

theorem guardWF (d : Nat) : (s.guard d).WF :=
  ⟨s.inputWF _,Polynomial.wf d⟩

theorem guardFresh (d i : Nat) (h : i ≠ 2) (k : i ≠ 3) (l : i ≠ 7) :
    (s.guard d).Fresh i := ⟨s.inputFresh _ _ h k, Polynomial.fresh d i k l⟩

theorem guardCorrect (h : s.Reflects) (d : Nat) (σ : Val) :
    sat σ (s.guard d) ↔
      (σ 2 = code s.G ∧ Bound.Check base (σ 3) (σ 2)) ∧ σ 7 = (σ 3 + 2)^d := by
  rw [guard, input, sat_conj, sat_conj, Numeral.sat_iff, s.check_correct h,
    Checker.checkCode_iff, Polynomial.sat_iff]

/-- The bound has a witness in the Hilbert theory at every fixed degree.
    No axiom about exponentiation is used. -/
theorem setupBound (d : Nat) :
    Provable base (imp (s.input s.G) (ex 7 (s.guard d))) := by
  let k := HProp.hilbertModal base Empty
  have hi := Provable.vac_of_fresh (b := base) (s.inputWF s.G)
    (s.inputFresh s.G 7 (by decide) (by decide))
  have hv := k.vac_imp hi (k.five 7 (neg (s.guard d)))
  have step := k.chain (Internal.pair (s.input s.G) (Polynomial.bound d))
    (k.post (Internal.into_ex (s.guard d) 7) _)
  exact (Internal.eliminate (k.swap step) hv).mp (Polynomial.total d)

end Reduction.Presentation

/-- Required of a proposed local replay invariant. The witness comparison
    6 ≤ 7 is added by point. The matrix can inspect the input and the
    bound, but cannot contain an unbounded quantifier. -/
structure ReplayCertificate (s : Presentation) where
  degree : Nat
  matrix : Fm
  bounded : matrix.bounded = true
  fresh : 1 ∉ matrix.vars
  initial : Provable base (imp (s.guard degree) (imp z (ex 6 (point 6 7 matrix))))
  step : Provable base (imp (atOne (point 6 7 matrix))
    (imp (s.guard degree) (imp succ (ex 6 (point 6 7 matrix)))))
  done : Provable base (imp (point 6 7 matrix)
    (imp (Form.eq 0 3) (imp (s.guard degree) (s.box (s.box s.G)))))

def ReplayCertificate.stages {s : Presentation} (r : ReplayCertificate s) :
    Stages base (s.input s.G) (s.box (s.box s.G)) where
  guard := s.guard r.degree
  matrix := r.matrix
  bounded := r.bounded
  fresh := r.fresh
  guardWF := s.guardWF _
  guard0 := s.guardFresh _ 0 (by decide) (by decide) (by decide)
  guard1 := s.guardFresh _ 1 (by decide) (by decide) (by decide)
  guard6 := s.guardFresh _ 6 (by decide) (by decide) (by decide)
  setup := s.setupBound _
  initial := r.initial
  step := r.step
  done := r.done

/-- Conditional internal result. An audit can inspect each outstanding
    arithmetic proof separately. -/
theorem conditional_SIT (s : Presentation)
    (literalChecks : s.Reflects) (diagonalGraph : s.RepresentsDiagonal)
    (pointwiseMP : s.Combines) (replay : ReplayCertificate s) :
    Provable base (imp (s.box s.Con) (s.box bot)) :=
  Iteration.internal_sit s literalChecks diagonalGraph pointwiseMP replay.stages

theorem conditional_SIT_neg (s : Presentation)
    (literalChecks : s.Reflects) (diagonalGraph : s.RepresentsDiagonal)
    (pointwiseMP : s.Combines) (replay : ReplayCertificate s) :
    Provable base (imp s.Con (neg (s.box s.Con))) :=
  (Provable.cp _ _).mp (conditional_SIT s literalChecks diagonalGraph pointwiseMP replay)

end SIT
