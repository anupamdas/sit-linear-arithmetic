import SIT.TypedDef
import SIT.ArityScan
import SIT.UniformPolynomial

/-!
# The ordinary Hilbert proof checker

This instance uses the concrete pair counter, the typed arity scan, the
matrix and name scans and the finite ordinary axiom patterns. The input
is an unshared word of formulas separated by the usual delimiter.
The chosen relational formula has this semantics on *all* assignments
of *all* models and an equivalent functional bounded formula.
-/
namespace SIT.OrdinaryH
open Semantics UniformB Form
open Param (Model)
open Scan.Grammar (counts)

def tests (m : Model) := MatrixScan.syntaxTests m (counts.form m)
def labels : Param.Family := fun m => (tests m).labels

theorem checker_exists :
    ∃ t : Graph.Test, Reads t labels ∧ IsBounded t scanLimit :=
  TreeTest.extract (f := counts.form) counts.form_def

noncomputable def checker : Graph.Test := Classical.choose checker_exists
noncomputable def theory := Fixed.withChecker checker

theorem reads : Reads checker labels := (Classical.choose_spec checker_exists).1
theorem bounded : IsBounded checker scanLimit := (Classical.choose_spec checker_exists).2

theorem functional :
    ∃ b : Functional.Formula, b.bounded = true ∧
      ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction → ∀ σ : Val D,
        (R.sat σ b ↔ R.sat σ (Functional.translate checker.check)) :=
  bounded.functional

theorem check_iff (m : Model) (σ : Val m.D) :
    m.M.sat σ checker.check ↔
      ∃ p a : m.R.Word, p.code = σ 3 ∧ a.code = σ 2 ∧
        (m.R.stream m.ind).accept (tests m).labels p a :=
  reads m σ

theorem box_iff (m : Model) (A : Fm) (σ : Val m.D) :
    m.M.sat σ (theory.box A) ↔
      ∃ p, (m.R.stream m.ind).accept (tests m).labels p (m.R.word (Words.word A)) :=
  reads.box m A σ

theorem diagonal_graph : theory.RepresentsDiagonal := Fixed.diagonal checker

theorem fixed_point :
    Provable Arithmetic.base (iff theory.G (imp (theory.box theory.G) bot)) :=
  Fixed.fixed_point checker

theorem d3_iff (A : Fm) :
    Provable Arithmetic.base (imp (theory.box A) (theory.box (theory.box A))) ↔
      WordReplay checker labels A :=
  reads.d3_iff A

theorem bounded_iff (A : Fm) (d : Nat) :
    Provable Arithmetic.base (replaySentence checker A d) ↔
      BoundedReplay checker labels A d :=
  reads.bounded_iff A d

end SIT.OrdinaryH
