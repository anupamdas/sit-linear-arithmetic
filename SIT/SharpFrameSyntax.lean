import SIT.SharpFrameDepth
import SIT.SharpTemplates
import SIT.SharpPrune

/-!
# Frames for the actual zero-level checker

The side test here is precisely the matrix test used in Syntax.exam,
including the sharp guards with MSP. The equations apply in every
zero-level model, with no size restriction on a schematic parameter.
-/
namespace SIT.Sharp.Syntax
open Schema FragCheck.Pattern.Printed Grammar MatrixScan FragLengthGraph
noncomputable section
variable {m : World} {w : m.R.Word}

def side (m : World) (w : m.R.Word) :=
  WellBounds w ∧ Absent w ∧ pass tallies lengthF w

theorem formation (m : World) :
    Formation (m := m.target) hasWords (tallies.form m) := by
  constructor
  · exact fun hx hy => tallies.form_eq hx hy
  · exact fun hx => tallies.form_zero hx
  · exact fun hx hy => tallies.form_succ hx hy
  · intro x y z hx hy hz
    rw [addW,FragWord.Word.cat_assoc]
    exact tallies.form_add hx hy hz
  · intro x y z hx hy hz
    rw [mulW,FragWord.Word.cat_assoc]
    exact tallies.form_mul hx hy hz
  · exact fun hx hy => tallies.form_le hx hy
  · exact (closed m).form_imp
  · exact (closed m).form_neg
  · exact (closed m).form_iff
  · exact (closed m).form_all
  · exact (closed m).form_bd

theorem ax_form (h : (labels m).ax w) : tallies.form m w := by
  rw [labels,Matcher.labels_eq] at h
  change (syntaxTests m.target (tallies.form m) (side m)).ax hasWords w at h
  exact (formation m).ax h

theorem ax_frame (h : (labels m).ax w) (A : Fm) {F : m.R.Word → m.R.Word}
    (hf : ∀ {a}, tallies.form m a → tallies.form m (F a))
    (hm : ∀ {a}, matrix tallies lengthF m a → matrix tallies lengthF m (F a)) :
    ∃ y, Frame (m := m.target) hasWords (tallies.form m) F
      (Marking.depth T0.axioms A) w y ∧ (labels m).ax y := by
  rw [labels,Matcher.labels_eq] at h ⊢
  have e : Schema.Preserves (m := m.target) (tallies.form m) (side m) F :=
    ⟨hf,hm⟩
  exact e.frame (hp := hasWords) h A

theorem ax_frame_id (h : (labels m).ax w) (A : Fm) :
    ∃ y, Frame (m := m.target) hasWords (tallies.form m) id
      (Marking.depth T0.axioms A) w y ∧ (labels m).ax y :=
  ax_frame h A (F := id) (fun g => g) (fun g => g)

end
end SIT.Sharp.Syntax
