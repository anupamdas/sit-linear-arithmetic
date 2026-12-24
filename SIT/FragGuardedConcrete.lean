import SIT.FragCheckConcreteBase
import SIT.FragDefBinary
import SIT.FragModalLabels
import SIT.FragPresentationDef
import SIT.FragAdmissionSound
import SIT.FragCheckGuardStandard

/-!
# Structural proof recognition in the guarded presentation

The finite arithmetic part is checked by literal comparison against the
actual extension list. The matrix test uses the given length graph in
every instruction guard. No additional proof rules are introduced.
-/
namespace SIT.FragCheck.GuardBridge
open FragBuss FragDef FragModal Pattern FragPresentation
noncomputable section

variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
    {L : Fm} (hL : Clean L) (hl : Means R L)

include H hl in
theorem base : R.graphs.Models (theory L hL.wf i).axioms :=
  models_extension R H.toBasic hl

include H hl in
theorem schema : FragCalc.Induction (theory L hL.wf i).allowed R.graphs :=
  sound H hl

def model := Model.ofBuss (T := theory L hL.wf i) H (base H hL hl) (schema H hL hl)

def matrix (L : Fm) : H.ring.Word → Prop :=
  Guarded.matrix (Concrete.model H hi) L i

theorem matrix_def : Delta H (matrix H hi L) :=
  Delta.reindex (H := (Concrete.model H hi).h)
    (Guarded.matrix_def (Concrete.model H hi) L i) H

theorem matrix_anchor {w : H.ring.Word} {n : Nat} (hw : w.code = H.ring.emb n) :
    matrix H hi L w ↔ Num.MatrixCode (admits L i) n :=
  Guarded.matrix_anchor (m := Concrete.model H hi) (i := i) (L := L) (w := w) hw

def tests : Syntax (model H hL hl) :=
  Concrete.testsWith (T := theory L hL.wf i) H hi
    (base H hL hl) (schema H hL hl) (matrix H hi L)

theorem closed : Closed (pos hL.wf hi) (tests H hi hL hl) :=
  Concrete.closedWith (T := theory L hL.wf i) H hi (base H hL hl) (schema H hL hl)
    (matrix H hi L) (pos hL.wf hi) (fun h => matrix_anchor H hi h)

theorem axiom_def : Delta H ((tests H hi hL hl).ax (pos hL.wf hi)) :=
  Delta.axWith (g := tests H hi hL hl) (pos hL.wf hi) hi
    (Concrete.form_def H hi) (Concrete.name_def H) (matrix_def H hi)

def labels := (tests H hi hL hl).labels (pos hL.wf hi)

theorem labels_def (Γ : Ctx D) : LabelBoth H Γ (labels H hi hL hl) :=
  Delta.labelsWith (g := tests H hi hL hl) (pos hL.wf hi) hi Γ
    (Concrete.form_def H hi) (Concrete.name_def H) (matrix_def H hi)

def check (p a : D) : Prop := Checks H hi (labels H hi hL hl) p a

theorem proof {Γ : Ctx D} {p a : Fn Γ} (hp : FragDef.Num R Γ p) (ha : FragDef.Num R Γ a) :
    Both R Γ (fun x => check H hi hL hl (p x) (a x)) :=
  (labels_def H hi hL hl Γ).codes hi hp ha

theorem standard (p a : Nat) :
    check H hi hL hl (H.ring.emb p) (H.ring.emb a) ↔
      checkCode (admits L i) (extension L) p a = true :=
  (closed H hi hL hl).toCorrect.accept (pos hL.wf hi) p a

theorem standard_iff (p a : Nat) :
    check H hi hL hl (H.ring.emb p) (H.ring.emb a) ↔
      Check (admits L i) (extension L) p a :=
  (standard H hi hL hl p a).trans checkCode_iff

theorem provable_iff (A : Fm) : (theory L hL.wf i).Proves A ↔
    ∃ p : Nat, check H hi hL hl (H.ring.emb p) (H.ring.emb (Words.code A)) := by
  simp only [standard]
  exact provable_iff_code

/-- These are modelwise witnesses with no free variables other than the
proof code and the formula code. -/
theorem binary :
    ∃ a b : Formula, a.test 1 = true ∧ b.piTest 1 = true ∧
      DefinesTwo R (check H hi hL hl) a ∧ DefinesTwo R (check H hi hL hl) b :=
  binary_both (P := check H hi hL hl) (proof H hi hL hl (firstInput R) (secondInput R))

theorem binary_standard :
    ∃ a : Formula, a.test 1 = true ∧ DefinesTwo R (check H hi hL hl) a ∧
      ∀ p q : Nat, ∀ σ : Semantics.Val D, σ 0 = H.ring.emb p → σ 1 = H.ring.emb q →
        (R.sat σ a ↔ checkCode (admits L i) (extension L) p q = true) := by
  obtain ⟨a,_,ha,_,ga,_⟩ := binary H hi hL hl
  refine ⟨a,ha,ga,?_⟩
  intro p q σ hp hq
  rw [ga.2 σ,hp,hq,standard]

end
end SIT.FragCheck.GuardBridge
