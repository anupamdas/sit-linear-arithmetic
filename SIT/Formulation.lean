import SIT.Fixed

/-! The two internal second incompleteness formulas for an explicit
arithmetic formula representing the proof relation. -/
namespace SIT
open Form Arithmetic Fixed Graph

abbrev IDelta0Proves (A : Fm) := Provable base A

def SITFormula (t : Test) : Fm :=
  imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con))

def SITPositive (t : Test) : Fm :=
  imp ((withChecker t).box (withChecker t).Con) ((withChecker t).box bot)

end SIT
