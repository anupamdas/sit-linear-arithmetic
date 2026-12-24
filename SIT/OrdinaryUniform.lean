import SIT.OrdinaryLaws
import SIT.Formulation

/-!
# Independence of the formula chosen for the structural algorithm

The hypothesis Reads specifies the entire stream relation, for arbitrary
values in every model. It does not follow from the standard instances.
-/
namespace SIT.OrdinaryH
open Semantics Graph Fixed UniformB Form
open Param (Model)
open Arithmetic (base)

theorem standard (σ : Arithmetic.Val) :
    Arithmetic.sat σ checker.check ↔ Checker.checkCode base (σ 3) (σ 2) = true :=
  theory.check_correct literal_checks σ

theorem same_box {t u : Test} (h : Reads t labels) (g : Reads u labels) (A : Fm) :
    Provable base (imp ((withChecker t).box A) ((withChecker u).box A)) := by
  refine Canon.complete ⟨((withChecker t).wellFormed.box _).1,
    ((withChecker u).wellFormed.box _).1⟩ ?_
  intro D nd M hb hi σ ha
  let m : Model := ⟨D,M,ringOps hb,hi⟩
  exact (g.box m A σ).mpr ((h.box m A σ).mp ha)

theorem transfer_d3 {t u : Test} (h : Reads t labels) (g : Reads u labels) (A : Fm)
    (r : Provable base (imp ((withChecker t).box A) ((withChecker t).box ((withChecker t).box A)))) :
    Provable base (imp ((withChecker u).box A) ((withChecker u).box ((withChecker u).box A))) := by
  let b := Reduction.Presentation.basis
  have h1 := b.chain (same_box g h A) r
  have h2 := b.chain h1 (same_box h g ((withChecker t).box A))
  exact b.chain h2 ((g.d2 anchors _ _).mp (g.d1 anchors (same_box h g A)))

theorem consistency_true : Arithmetic.valid theory.Con :=
  fun σ h => Arithmetic.consistent ((correct_box bot σ).mp h)

end SIT.OrdinaryH
