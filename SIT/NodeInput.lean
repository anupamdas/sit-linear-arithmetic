import SIT.NodeCases
import SIT.VarCert
import SIT.GenTable

/-! # Recovering the actual premise and size budget at each argument

Formula entries have their selected line in the previously printed
certificate proof. Name entries use the internal binary construction.
-/
namespace SIT.NodeCert
open Semantics.RingOps Scan OrdinaryH WordReplay NodeLayout
open Scan.Grammar (counts)
open Param (Model)
open BodyPass.Layout (input_form)

variable {W : List Nat} {k D : Nat} {m : Model} {n : m.D}
  {p t q a u : m.R.Word} {s : Mode} {i : Bool}

theorem input_data (vc : VarCert.Case W D)
    (ht : (m.R.stream m.ind).checked ((typedSpec W k).row m n p) t)
    (hq : Certified t q) (ha : (layout W).input counts m n t i a u)
    (h : (kind s i).check m a) {x : m.R.Word} (le : m.M.le a.scale x.scale) :
    ∃ y : m.R.Word, counts.form m y ∧
      m.M.le y.scale (power m (ModelMark.weight m x) ((layout W).cost+1)) ∧
      u = m.R.word (NameDescriptions.headers W) ⋄ y ∧
      Available (labels m) D q x (line (kind s i).formula u) := by
  have lw : m.M.le a.scale (ModelMark.weight m x) :=
    m.R.trans le (Word.left_le_cat_scale m.ind x (m.R.stream m.ind).sep)
  have bound {y : m.R.Word} {K : Nat} (lo : m.M.le y.scale u.scale)
      (hi : m.M.le u.scale (power m a.scale K)) (lk : K ≤ (layout W).cost) :
      m.M.le y.scale (power m (ModelMark.weight m x) ((layout W).cost+1)) :=
    m.R.trans lo (m.R.trans hi (m.R.trans (power_mono lw K)
      (power_le_power (x ⋄ (m.R.stream m.ind).sep) (Nat.le.step lk))))
  cases i
  · have hn : NameDescriptions.Describes W n a u := ha
    obtain ⟨y,fy,ly,ey⟩ := NameTemplates.unwrapped hn
    obtain ⟨w,scale,proof⟩ := (vc hn s h).mono (power_mono lw D)
    have lk : NameDescriptions.cost W ≤ (layout W).cost :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    exact ⟨y,fy,bound ly hn.out.2.2 lk,ey,Available.proof proof scale⟩
  · have hf : Typed s m a := h
    have hit := (input_form ha).2
    have member := hq _ _ hit _ hf.selected
    obtain ⟨r,hr⟩ := hit
    obtain ⟨row,_,form⟩ := ht.2.2 r a u hr
    obtain ⟨y,fy,ly,ey⟩ := AuxGen.printed_of_rule row.1 form
    obtain ⟨_,_,_,rfl,scale⟩ := row
    exact ⟨y,fy,bound ly scale (Nat.le_refl _),ey,Available.earlier member D x⟩

end SIT.NodeCert
