import SIT.OrdinaryLaws
import SIT.LiftEnd

/-! Unary arithmetic tests used in type certificates. The scan limit
is eliminated by its fixed polynomial graph. The unary argument is
always at 0, as in the lifted provability line. -/

namespace SIT.Aux
open Semantics UniformB Form
open Param (Model)
open Scan.Grammar (counts)

abbrev Test := ∀ m : Model, m.R.Word → Prop

def HasCode (F : Test) (m : Model) (n : m.D) :=
  ∃ w : m.R.Word, w.code = n ∧ F m w

theorem unary_exists {F : Test} (h : TreeTest F) :
    ∃ p : Fm, p.WF ∧ (∀ i, i ≠ 0 → p.Fresh i) ∧
      ∀ m : Model, ∀ σ : Val m.D, m.M.sat σ p ↔ HasCode F m (σ 0) := by
  have d : Pred (capped scanLimit) (fun m i => HasCode F m i.2) := by
    refine Pred.congr (Pred.decode (capped.k scanLimit) (capped.second scanLimit)
      (q := fun m i w => m.M.le (Scan.cap w) (scanLimit m i.2) ∧ F m w) ?_) ?_
    · intro Δ ρ e w hw
      exact h ((capped.k scanLimit).lift e) ((capped.limit scanLimit).lift e) hw
    · intro m i
      constructor
      · rintro ⟨w,he,_,hf⟩; exact ⟨w,he,hf⟩
      · rintro ⟨w,he,hf⟩
        exact ⟨w,he,scanLimit_covers (he ▸ w.scale_le_code),hf⟩
  obtain ⟨a,ha,fr,s⟩ := d.eliminate scanLimit_computable
  refine ⟨all 2 (all 3 (imp (Form.eq 3 0) a)),⟨trivial,ha⟩,?_,?_⟩
  · intro i hi
    by_cases i2 : i = 2
    · exact Or.inl i2
    by_cases i3 : i = 3
    · exact Or.inr (Or.inl i3)
    exact Or.inr (Or.inr ⟨by simp [Form.eq,Fresh,Atom.vars,i3,hi],
      fr i (by change i ∉ [2,3]; simp [i2,i3])⟩)
  · intro m σ
    have sat (ρ : Val m.D) := s m ρ (ρ 2,ρ 3) ⟨rfl,rfl,by simp⟩
    simp only [Str.sat,Form.eq,Str.atomic,sat,set_self,
      set_other (by decide : 0 ≠ 3),set_other (by decide : 0 ≠ 2)]
    exact ⟨fun h => h (σ 0) (σ 0) rfl,by rintro h _ _ rfl; exact h⟩

theorem boundTest : TreeTest (fun _ => MatrixScan.Bounded) :=
  fun k hn hw => (hw.scanCapLe hn k).and (hw.bounded k)

theorem absentTest : TreeTest (fun _ => MatrixScan.Absent) :=
  fun k hn hw => (hw.scanCapLe hn k).and (hw.absent k)

noncomputable def isForm := Classical.choose (unary_exists counts.form_def)
noncomputable def isBounded := Classical.choose (unary_exists boundTest)
noncomputable def isAbsent := Classical.choose (unary_exists absentTest)

theorem isForm_wf : isForm.WF := (Classical.choose_spec (unary_exists counts.form_def)).1
theorem isBounded_wf : isBounded.WF := (Classical.choose_spec (unary_exists boundTest)).1
theorem isAbsent_wf : isAbsent.WF := (Classical.choose_spec (unary_exists absentTest)).1

theorem isForm_fresh {i : Nat} (h : i ≠ 0) : isForm.Fresh i :=
  (Classical.choose_spec (unary_exists counts.form_def)).2.1 i h

theorem isBounded_fresh {i : Nat} (h : i ≠ 0) : isBounded.Fresh i :=
  (Classical.choose_spec (unary_exists boundTest)).2.1 i h

theorem isAbsent_fresh {i : Nat} (h : i ≠ 0) : isAbsent.Fresh i :=
  (Classical.choose_spec (unary_exists absentTest)).2.1 i h

theorem sat_isForm (m : Model) (σ : Val m.D) :
    m.M.sat σ isForm ↔ ∃ w : m.R.Word, w.code = σ 0 ∧ counts.form m w :=
  (Classical.choose_spec (unary_exists counts.form_def)).2.2 m σ

theorem sat_isBounded (m : Model) (σ : Val m.D) :
    m.M.sat σ isBounded ↔ ∃ w : m.R.Word, w.code = σ 0 ∧ MatrixScan.Bounded w :=
  (Classical.choose_spec (unary_exists boundTest)).2.2 m σ

theorem sat_isAbsent (m : Model) (σ : Val m.D) :
    m.M.sat σ isAbsent ↔ ∃ w : m.R.Word, w.code = σ 0 ∧ MatrixScan.Absent w :=
  (Classical.choose_spec (unary_exists absentTest)).2.2 m σ

end SIT.Aux
