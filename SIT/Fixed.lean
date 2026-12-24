import SIT.Graph
import SIT.HeaderDSL
import SIT.Main

/-!
The diagonal graph is now an explicit formula, common to all candidate
checkers. Its numeralwise representation theorem is proved in H.
-/
namespace SIT.Fixed
open Arithmetic Form Graph

def diagonalCode (n : Nat) := Header.F n (Header.r n) (Header.t n)

def algorithm : Computation diagonalCode where
  cert := Header.Cert
  formula := HeaderDSL.formula
  vars := HeaderDSL.vars
  eval := HeaderDSL.eval
  total := Header.cert_exists
  unique := fun _ _ _ => Header.cert_sound

def withChecker (t : Test) := presentation algorithm t

theorem represents (n : Nat) :
    Provable base (imp (Numeral.num 4 n)
      (iff algorithm.formulaGraph (Numeral.num 2 (diagonalCode n)))) :=
  algorithm.represents n

theorem diagonal (t : Test) : (withChecker t).RepresentsDiagonal := by
  intro n
  rw [Header.applyCode_eq _ rfl rfl]
  exact represents n

theorem fixed_point (t : Test) :
    Provable base (iff (withChecker t).G
      (imp ((withChecker t).box (withChecker t).G) bot)) :=
  ((withChecker t).laws (diagonal t)).fixedPoint

theorem sit (t : Test) (literals : (withChecker t).Reflects)
    (combine : (withChecker t).Combines) (replay : ReplayCertificate (withChecker t)) :
    Provable base (imp ((withChecker t).box (withChecker t).Con) ((withChecker t).box bot)) :=
  conditional_SIT _ literals (diagonal t) combine replay

end SIT.Fixed
