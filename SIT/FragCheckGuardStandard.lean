import SIT.FragCheckGuardRank
import SIT.FragWellBounds

/-!
# Exact induction-matrix check for the functional guards

The repeated-bound and freshness tests apply to the entire word,
including guards. This agrees with the checker even if the supplied
fixed length graph contains a malformed subformula.
-/
namespace SIT.FragCheck.Guarded
open FragDef FragTable FragScan FragMatrixScan Words FragPresentation
open Fold (parser printed)
noncomputable section

def matrix (m : Model) (L : Fm) (i : Nat) (w : m.R.Word) :=
  (parser m).form w ∧ WellBounds w ∧ Absent w ∧ holds m L i true w

theorem matrix_def (m : Model) (L : Fm) (i : Nat) : Delta m.h (matrix m L i) := by
  intro Γ a ha
  exact ((parser m).test ha).and
    ((well_bounds_def m ha).and (ha.absent.and (holds_def m L i true ha)))

theorem matrix_standard (m : Model) (L : Fm) (i : Nat) (A : Fm) :
    matrix m L i (m.R.word (word A)) ↔ admits L i A = true ∧ A.WF ∧ 1 ∉ A.vars := by
  have r := Reads.formula m A
  rw [matrix,and_iff_right (printed m A),well_bounds_standard,r.absent,admits_iff]
  constructor
  · rintro ⟨h,k,p⟩
    exact ⟨(holds_standard m L A i true h).mp p,h,k⟩
  · rintro ⟨p,h,k⟩
    exact ⟨h,k,(holds_standard m L A i true h).mpr p⟩

theorem matrix_anchor {m : Model} {L : Fm} {i : Nat} {w : m.R.Word} {n : Nat}
    (hw : w.code = m.R.emb n) :
    matrix m L i w ↔ FragCheck.Num.MatrixCode (admits L i) n := by
  constructor
  · intro h
    obtain ⟨A,rfl⟩ := FragScan.Grammar.Tallies.form_decode (T := FragScan.Grammar.tallies) hw h.1
    exact ⟨A,m.R.inj ((m.R.word_code _).symm.trans hw),(matrix_standard m L i A).mp h⟩
  · rintro ⟨A,rfl,h⟩
    have e := FragWord.Word.code_inj m.ind (hw.trans (m.R.word_code (word A)).symm)
    rw [e]
    exact (matrix_standard m L i A).mpr h

end
end SIT.FragCheck.Guarded
