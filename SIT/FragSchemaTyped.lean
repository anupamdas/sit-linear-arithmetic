import SIT.FragSchemaDepth
import SIT.FragGuardedConcrete

/-!
# Axiom frames for the concrete guarded parser

Every accepted internal axiom is an internal formula. Its inspected
constructors are covered by the fixed depth used in the marking pass.
The transport statement requires preservation of the actual guarded
matrix property, including its rank and its literal guards.
-/

namespace SIT.FragCheck.GuardBridge
open FragBuss FragModal Pattern Pattern.Printed FragPresentation FragScan.Grammar
open FragMatrixScan Marking
noncomputable section

variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
    {L : Fm} (hL : Clean L) (hl : Means R L)

def side (L : Fm) (x : H.ring.Word) :=
  WellBounds (m := Concrete.model H hi) x ∧ Absent (m := Concrete.model H hi) x ∧
    Guarded.holds (Concrete.model H hi) L i true x

theorem tests_eq : tests H hi hL hl =
    syntaxTests (model H hL hl) (Concrete.form H hi) (side H hi L) := rfl

theorem formation : Formation (m := model H hL hl) (pos hL.wf hi) (Concrete.form H hi) := by
  let m := Concrete.model H hi
  constructor
  · intro x y hx hy
    exact tallies.form_eq (m := m) (a := x) (b := y) hx hy
  · intro x hx
    exact tallies.form_zero (m := m) (a := x) hx
  · intro x y hx hy
    exact tallies.form_succ (m := m) (a := x) (b := y) hx hy
  · intro x y z hx hy hz
    rw [addW,FragWord.Word.cat_assoc]
    exact tallies.form_add (m := m) (a := x) (b := y) (c := z) hx hy hz
  · intro x y z hx hy hz
    rw [mulW,FragWord.Word.cat_assoc]
    exact tallies.form_mul (m := m) (a := x) (b := y) (c := z) hx hy hz
  · intro x y hx hy
    exact tallies.form_le (m := m) (a := x) (b := y) hx hy
  · exact (closed H hi hL hl).form_imp
  · exact (closed H hi hL hl).form_neg
  · exact (closed H hi hL hl).form_iff
  · exact (closed H hi hL hl).form_all
  · exact (closed H hi hL hl).form_bd

variable {w : H.ring.Word}

theorem ax_form (h : (tests H hi hL hl).ax (pos hL.wf hi) w) : Concrete.form H hi w :=
  by
    rw [tests_eq] at h
    exact (formation H hi hL hl).ax h

theorem ax_frame (h : (tests H hi hL hl).ax (pos hL.wf hi) w) (A : Fm)
    {F : H.ring.Word → H.ring.Word}
    (hf : ∀ {a}, Concrete.form H hi a → Concrete.form H hi (F a))
    (hm : ∀ {a}, matrix H hi L a → matrix H hi L (F a)) :
    ∃ y, Frame (m := model H hL hl) (pos hL.wf hi) (Concrete.form H hi) F
      (depth (extension L) A) w y ∧ (tests H hi hL hl).ax (pos hL.wf hi) y := by
  have e : Preserves (m := model H hL hl) (Concrete.form H hi) (side H hi L) F :=
    ⟨hf,hm⟩
  exact e.frame (hp := pos hL.wf hi) h A

theorem ax_frame_id (h : (tests H hi hL hl).ax (pos hL.wf hi) w) (A : Fm) :
    ∃ y, Frame (m := model H hL hl) (pos hL.wf hi) (Concrete.form H hi) id
      (depth (extension L) A) w y ∧ (tests H hi hL hl).ax (pos hL.wf hi) y :=
  ax_frame H hi hL hl h A (F := id) (fun g => g) (fun g => g)

end
end SIT.FragCheck.GuardBridge
