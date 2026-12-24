import SIT.OrdinaryBounded

/-!
# Internal second incompleteness for the ordinary Hilbert proof predicate

The fixed tester is OrdinaryH.checker. It checks an ordinary proof
string in every model, by check_iff. The test has a uniformly equivalent
bounded functional formula, by FunctionalBound.sat_test.
-/
namespace SIT.OrdinaryH
open Semantics Form Words Graph Fixed UniformB
open Arithmetic (base)
open Param (Model)

theorem polynomial (A : Fm) :
    ∃ d : Nat, Provable base (replaySentence checker A d) :=
  UniformResult.bound reads A

theorem arbitrary_words (A : Fm) :
    ∃ d : Nat, ∀ (m : Model) (p : m.R.Word),
      (m.R.stream m.ind).accept (labels m) p (m.R.word (word A)) →
        ∃ q : m.R.Word, m.M.le q.code (Scan.power m (m.R.addFn p.code (m.R.emb 2)) d) ∧
          (m.R.stream m.ind).accept (labels m) q (m.R.word (word (theory.box A))) := by
  obtain ⟨d,h⟩ := polynomial A
  exact ⟨d,(bounded_iff A d).mp h⟩

theorem bounded_functional (A : Fm) :
    ∃ d : Nat, (FunctionalBound.matrix A d).bounded = true ∧
      ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
        ∀ σ : Val D, R.sat σ (.all 3 (FunctionalBound.matrix A d)) := by
  obtain ⟨d,h⟩ := polynomial A
  exact ⟨d,FunctionalBound.matrix_bounded A d,FunctionalBound.transfer A d h⟩

theorem d3 (A : Fm) :
    Provable base (imp (theory.box A) (theory.box (theory.box A))) := by
  obtain ⟨d,h⟩ := polynomial A
  exact (d3_iff A).mpr ((bounded_iff A d).mp h).replay

theorem sit_positive :
    Provable base (imp (theory.box theory.Con) (theory.box bot)) := by
  have laws := theory.laws diagonal_graph
  have b := Reduction.Presentation.basis
  have g := Modal.sit b bot theory.box theory.G (fun ha => d1 ha) d2
    laws.forward laws.reverse (d3 theory.G)
  have hc : Provable base (imp theory.Con (imp (theory.box bot) bot)) := .absurd _ _
  exact b.chain ((d2 _ _).mp (d1 hc)) g

theorem sit :
    Provable base (imp theory.Con (neg (theory.box theory.Con))) :=
  (Provable.cp _ _).mp sit_positive

theorem uniform_d3 {t : Graph.Test} (h : Reads t labels) (A : Fm) :
    Provable base (imp ((withChecker t).box A) ((withChecker t).box ((withChecker t).box A))) :=
  transfer_d3 reads h A (d3 A)

theorem uniform_sit {t : Graph.Test} (h : Reads t labels) : IDelta0Proves (SITFormula t) :=
  h.sit_of_replay anchors ((h.d3_iff _).mp (uniform_d3 h _))

theorem checked : ∃ p, Checker.checkCode base p (code (SITFormula checker)) = true :=
  Checker.provable_iff_code.mp sit

theorem consistency_unprovable : ¬ Provable base theory.Con := by
  intro hc
  exact Arithmetic.consistent ((correct_box bot (fun _ => 0)).mp
    (Arithmetic.provable_valid (sit_positive.mp (d1 hc)) _))

theorem functional_sit {D : Type} (R : Functional.Ops D) (hd : R.Discrete) (hi : R.Induction)
    (σ : Val D) : R.sat σ (Functional.translate (SITFormula checker)) :=
  (Functional.translate_sat R σ _).mpr (Semantics.Str.sound hd.models hi.graphs sit σ)

end SIT.OrdinaryH

theorem SIT.IDelta0_proves_SIT_H :
    SIT.IDelta0Proves (SIT.SITFormula SIT.OrdinaryH.checker) :=
  SIT.OrdinaryH.sit
