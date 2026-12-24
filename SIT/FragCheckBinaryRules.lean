import SIT.FragCheckBinaryStable

/-! # Binary formula, variable, rank and induction-matrix certificates -/

namespace SIT.FragPositive.Binary
open FragNode FragScan FragMatrixScan FragCheck Words
open FragScan.Grammar (tallies)
open Patterns (chain)
open FragTable (Model)
noncomputable section

def form : Field := ⟨_,isForm⟩
def absent : Field := ⟨_,isAbsent⟩
def well : Field := ⟨_,isWellBound⟩
def rank (L : Fm) (k : Nat) (b : Bool) : Field := ⟨_,isRank L k b⟩
def matrix (L : Fm) (i : Nat) : Field := ⟨_,isMatrix L i⟩

def formImp : Transfer :=
  ⟨.imp,[],form,fun _ _ hf _ => tallies.form_imp (hf false) (hf true)⟩

def formIff : Transfer :=
  ⟨.iff,[],form,fun _ _ hf _ => tallies.form_iff_tag (hf false) (hf true)⟩

def absentPair (d : Tok) (h : d ≠ .tick) : Transfer where
  tag := d
  needs := [⟨false,absent⟩,⟨true,absent⟩]
  result := absent
  valid m w f u := (Absent.cat_iff (Ends.token h)).mpr ⟨Absent.token h,
    (Absent.cat_iff (f false).endsScan).mpr
      ⟨u ⟨false,absent⟩ (by simp),u ⟨true,absent⟩ (by simp)⟩⟩

def wellPair (d : Tok) (h : d ≠ .bd) : Transfer where
  tag := d
  needs := [⟨false,well⟩,⟨true,well⟩]
  result := well
  valid m w f u := (WellBounds.tag h).mpr ((WellBounds.cat_iff (f false).closedScan).mpr
    ⟨u ⟨false,well⟩ (by simp),u ⟨true,well⟩ (by simp)⟩)

def rankImp (L : Fm) (k : Nat) (b : Bool) : Transfer where
  tag := .imp
  needs := [⟨false,rank L k (!b)⟩,⟨true,rank L k b⟩]
  result := rank L k b
  valid m w f u := (Guarded.imp (tallies.form_imp (f false) (f true))
    (f false) (f true) L k b).mpr
      ⟨u ⟨false,rank L k (!b)⟩ (by simp),u ⟨true,rank L k b⟩ (by simp)⟩

def rankIff (L : Fm) (k : Nat) (b : Bool) : Transfer where
  tag := .iff
  needs := [⟨false,rank L k false⟩,⟨true,rank L k true⟩,
    ⟨true,rank L k false⟩,⟨false,rank L k true⟩]
  result := rank L k b
  valid m w f u := (Guarded.iff (tallies.form_iff_tag (f false) (f true))
    (f false) (f true) L k b).mpr
      ⟨u ⟨false,rank L k false⟩ (by simp),u ⟨true,rank L k true⟩ (by simp),
       u ⟨true,rank L k false⟩ (by simp),u ⟨false,rank L k true⟩ (by simp)⟩

def matrixPair (L : Fm) (k : Nat) (r : Transfer)
    (hd : r.tag ≠ .tick) (he : r.tag ≠ .bd)
    (hf : ∀ (m : Model) (x y : m.R.Word), tallies.form m x → tallies.form m y →
      tallies.form m (m.R.word [r.tag] ⋄ x ⋄ y))
    (hr : r.result = rank L k true) : Transfer where
  tag := r.tag
  needs := [⟨false,well⟩,⟨true,well⟩,⟨false,absent⟩,⟨true,absent⟩] ++ r.needs
  result := matrix L k
  valid := by
    intro m w f u
    have g := r.valid m w f (fun n hn => u n (List.mem_append_right _ hn))
    rw [hr] at g
    refine ⟨hf m _ _ (f false) (f true),?_,?_,g⟩
    · exact (WellBounds.tag he).mpr ((WellBounds.cat_iff (f false).closedScan).mpr
        ⟨u ⟨false,well⟩ (by simp),u ⟨true,well⟩ (by simp)⟩)
    · exact (Absent.cat_iff (Ends.token hd)).mpr ⟨Absent.token hd,
        (Absent.cat_iff (f false).endsScan).mpr
          ⟨u ⟨false,absent⟩ (by simp),u ⟨true,absent⟩ (by simp)⟩⟩

def matrixImp (L : Fm) (k : Nat) :=
  matrixPair L k (rankImp L k true) (by intro h; cases h) (by intro h; cases h)
    (fun _ _ _ => tallies.form_imp) rfl

def matrixIff (L : Fm) (k : Nat) :=
  matrixPair L k (rankIff L k true) (by intro h; cases h) (by intro h; cases h)
    (fun _ _ _ => tallies.form_iff_tag) rfl

theorem form_imp_proof {i : Nat} (hi : 1 ≤ i) :
    FragCalc.Provable (T i).allowed (T i).axioms
      (chain [checked false,checked true]
        (NodeCert.cert isForm.body ((fol Bool).atVar 0 (raw .imp)))) :=
  formImp.proof hi

theorem form_imp_rate {i : Nat} (hi : 1 ≤ i) (hp : (T i).Positive) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, FragCalc.Stable.Rate hp C D E [readCert W false,readCert W true]
        (NodeCert.cert isForm.body ((fol Bool).atVar 0 (wrapped W .imp))) :=
  formImp.rate hi hp

end
end SIT.FragPositive.Binary
