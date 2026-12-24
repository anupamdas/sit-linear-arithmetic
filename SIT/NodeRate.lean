import SIT.NodeProof
import SIT.NodeEquationProof

/-! Wrapping the result *after* obtaining the fixed proof.
No member of the finite set of template variables depends on the input. -/
namespace SIT.NodeCert
open Form Semantics Scan Words Aux
open Param (Model)
open Patterns (chain)
open Arithmetic (base)
open Scan.Grammar (formTags slots)
variable {d : Tok} {s : Mode} {W : List Nat} {P : Type}

theorem fresh_embed {a : Fm} {i : Nat} (h : a.Fresh i) : (a.embed : Form P).Fresh i := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem raw_wf (d : Tok) : (raw d).WF := by
  unfold raw
  split
  · exact raw1_wf _
  · exact raw2_wf _
  · exact raw3_wf _

theorem raw_fresh (d : Tok) {i : Nat} (hi : i ≠ 0) : (raw d).Fresh i := by
  unfold raw
  split
  · by_cases h : i = 2
    · exact Or.inl h
    exact Or.inr ⟨fresh_embed (ctor1_fresh d h hi),h⟩
  · by_cases h : i = 2
    · exact Or.inl h
    by_cases k : i = 3
    · exact Or.inr (.inl k)
    exact Or.inr (.inr ⟨fresh_embed (ctor_fresh d h k hi),h,k⟩)
  · by_cases h : i = 2
    · exact Or.inl h
    by_cases k : i = 3
    · exact Or.inr (.inl k)
    by_cases l : i = 4
    · exact Or.inr (.inr (.inl l))
    exact Or.inr (.inr (.inr ⟨fresh_embed (ctor3_fresh d h k l hi),h,k,l⟩))

theorem cert_subst {Q : Type} (F : Fm) (p : Nat → Form P) (g : P → Nat → Form Q) :
    (cert F p).subst g = cert F (fun i => (p i).subst g) := by
  simp [cert,ex,conj,Form.eq,subst]

theorem cert_leaf (F : Fm) (i : P) {Q : Type} (g : P → Nat → Form Q) :
    (cert F (hole i)).subst g = cert F (g i) := cert_subst _ _ _

theorem cert_wrap (hw : 0 ∉ W) (s : Mode) (d : Tok) :
    Stable base (imp ((goal (formulaClass s) (raw d)).subst (pass W 0))
      (goal (formulaClass s) (NodeEquation.wrapped W (raw d)))) := by
  have h := Stable.rewrap_context (b := base) (W := W) 0
    (cert (test s) (hole false)) (var_cert_wf (formulaClass s) false)
    (fun _ => raw d) (fun _ => raw_wf _)
    (fun _ i bi => raw_fresh _ (fun he => hw (he ▸ bi)))
  rw [cert_leaf,cert_leaf] at h
  unfold goal
  rw [cert_subst]
  exact (Stable.modal base Nat).eqv_fwd h

theorem chain_map (ps : List F) {A B : F} (h : Stable base (imp A B)) :
    Stable base (imp (chain ps A) (chain ps B)) := by
  induction ps with
  | nil => exact h
  | cons p _ ih => exact (Stable.core base Nat).post ih p

noncomputable def translated (W : List Nat) (s : Mode) (d : Tok) :=
  (premises s d).map (·.subst (pass W 0))
noncomputable def result (W : List Nat) (s : Mode) (d : Tok) :=
  goal (formulaClass s) (NodeEquation.wrapped W (raw d))

def Covers (W xs : List Nat) := ∀ i ∈ xs, i ≠ 0 → i ∈ W

theorem parent_rate (hd : Allowed s d) :
    ∃ xs, ∀ W, 0 ∉ W → Covers W xs → ∀ C D, ∃ E,
      Stable.Rate C D E (translated W s d) (result W s d) := by
  obtain ⟨xs,h⟩ := stable_template (parent hd) 0
  refine ⟨xs,?_⟩
  intro W hw hW C D
  have g := h W hW
  have e (ps : List F) (A : F) : (chain ps A).subst (pass W 0) =
      chain (ps.map (·.subst (pass W 0))) (A.subst (pass W 0)) := by
    induction ps with
    | nil => rfl
    | cons p _ ih => exact congrArg (imp _) ih
  rw [e] at g
  exact ((chain_map _ (cert_wrap hw s d)).mp g).fits.emit C D

end SIT.NodeCert
