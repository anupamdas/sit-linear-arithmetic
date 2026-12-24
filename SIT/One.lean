import SIT.ProofDef
import SIT.Literals

/-! This existence theorem does not specify the behavior of the checker
at nonstandard inputs. -/
namespace SIT.One
open Form Arithmetic Graph Literals Fixed

theorem checker_exists : ∃ t : Test, Correct t :=
  from_pred (Rep.Num.check proofNumber formulaNumber)

noncomputable def checker : Test := Classical.choose checker_exists
noncomputable def theory := withChecker checker

theorem literal_checks : theory.Reflects :=
  reflects (Classical.choose_spec checker_exists)

theorem diagonal_graph : theory.RepresentsDiagonal := diagonal checker

theorem d1 {a : Fm} (h : Provable base a) : Provable base (theory.box a) :=
  theory.d1 literal_checks h

theorem fixed_point : Provable base (iff theory.G (imp (theory.box theory.G) bot)) :=
  Fixed.fixed_point checker

theorem correct_box (a : Fm) (σ : Arithmetic.Val) :
    sat σ (theory.box a) ↔ Provable base a :=
  theory.box_correct literal_checks a σ

theorem g_unprovable : ¬Provable base theory.G := by
  intro hg
  exact consistent (((theory.laws diagonal_graph).forward.mp hg).mp (d1 hg))

theorem g_true : valid theory.G := by
  intro σ
  apply provable_valid (theory.laws diagonal_graph).reverse σ
  intro hb
  exact False.elim (g_unprovable ((correct_box _ _).mp hb))

theorem sit_of_combine_replay (t : Test) (c : Correct t)
    (mp : (withChecker t).Combines) (r : ReplayCertificate (withChecker t)) :
    Provable base (imp ((withChecker t).box (withChecker t).Con) ((withChecker t).box bot)) :=
  Fixed.sit t (reflects c) mp r

end SIT.One
