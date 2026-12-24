import SIT.FragPositiveGuard
import SIT.FragGBindGives
import SIT.FragFiniteCounter

/-!
# Internal second incompleteness at every positive level

The proof string inspected by the arithmetic formula and the outer proof
both use the ordinary guarded presentation at the very same level.
The growth exponent is a standard natural depending on the level and
the fixed target formula. It precedes all model and input quantifiers.
-/
namespace SIT.FragPositive
open FragBuss FragNode FragModal FragModal.Replay Form Words
noncomputable section

variable {i : Nat} (hi : 1 ≤ i)
include hi

theorem quantified : Replay.Quantified hi := by
  obtain ⟨xs,x⟩ := GBind.budget hi
  refine ⟨xs,?_⟩
  intro W hw cov
  obtain ⟨E,rate⟩ := x W hw cov
  have f : Replay.GuardBlock hi W E := by
    intro D R H t a q u ρ z m inv pat valid rd r req guard need fa fg
    exact GBind.produce rate inv pat valid rd r req guard need fa fg
  exact ⟨E,fun H => f.apply H⟩

theorem polynomial (A : Fm) :
    ∃ d, (T i).Proves (UniformB.replaySentence (checker i) A d) :=
  Replay.polynomial (Replay.nodes (quantified hi) A) (Replay.frames hi)

theorem d3 (A : Fm) : (T i).Proves (imp (box i A) (box i (box i A))) := by
    obtain ⟨_,pr⟩ := polynomial hi A
    have w := (Fixed.withChecker (checker i)).wellFormed
    refine (equivalent hi (A := imp (box i A) (box i (box i A)))
      ⟨(w.box _).1,(w.box _).1⟩).mpr ?_
    intro D R H
    have L := length_meaning H hi
    exact (reads hi H L).d3
      (FragCalc.sound (FragCheck.GuardBridge.base H FragU.cleanLength L)
        (FragCheck.GuardBridge.schema H FragU.cleanLength L) pr)

theorem sit : (T i).Proves (SITFormula (checker i)) :=
  sit_of_d3 hi (d3 hi (G i))

theorem checked :
    ∃ p, checkCode i p (code (imp (Con i) (neg (box i (Con i))))) = true :=
  (check_iff _).mp (sit hi)

theorem independent_Con :
    ¬ (T i).Proves (Con i) ∧ ¬ (T i).Proves (neg (Con i)) :=
  ⟨not_Con_of_sit hi (sit hi),not_neg_Con hi⟩

theorem con_iff_G : (T i).Proves (iff (Con i) (G i)) :=
  ((FragCalc.Provable.ax (.iI _ _)).mp ((sit_iff_Con_G hi).mp (sit hi))).mp (G_to_Con hi)

theorem models {D : Type} {R : Ops D} (H : R.Models i) :
    R.graphs.Valid (imp (Con i) (neg (box i (Con i)))) :=
  FragCalc.sound (FragCheck.GuardBridge.base H FragU.cleanLength (length_meaning H hi))
    (FragCheck.GuardBridge.schema H FragU.cleanLength (length_meaning H hi)) (sit hi)

end
end SIT.FragPositive

namespace SIT
open FragPositive Form

theorem positive_proves_SIT {i : Nat} (hi : 1 ≤ i) :
    (T i).Proves (imp (Con i) (neg (box i (Con i)))) := sit hi

theorem T11_proves_SIT :
    (T 1).Proves (imp (Con 1) (neg (box 1 (Con 1)))) := positive_proves_SIT (Nat.le_refl 1)

end SIT
