import SIT.NodePass
import SIT.NameProof

/-!
# Replay for the finite arithmetic base

Every arithmetic base formula is fixed and the depth allowance covers
it in full. The structural table therefore recovers precisely its usual
description, and a single standard proof supplies its lifted line in
all models. Take a finite maximum over the base to get a common rate.
-/
namespace SIT.NodeLayout
open Semantics Scan Words OrdinaryH UniformB
open Arithmetic (base)
open Param (Model)
open SIT.WordReplay
open NameTemplates (Proof)

variable {W : List Nat} {A B : Fm} {m : Model} {k C : Nat} {p t q a : m.R.Word}

theorem basic_provable (hw : 0 ∉ W) (hb : B ∈ base) :
    Provable base (star checker (desc W B)) := by
  refine Canon.complete (star_wf checker (describes hw B).1) ?_
  intro D nd M hM hi σ
  let s : Model := ⟨D,M,ringOps hM,hi⟩
  apply (reads.star_iff (describes hw B) s σ).mpr
  apply (reads.box s B σ).mpr
  exact OrdinaryH.ax ((tests s).ax_basic hb)

theorem fixed_emit {B : Fm} (h : Provable base B) :
    ∃ C, ∀ {m : Model} {q a : m.R.Word}, Good (labels m) q →
      Emits (labels m) C q a (m.R.word (word B)) := by
  obtain ⟨C,g⟩ := Proof.fixed h
  refine ⟨C,?_⟩
  intro m q a hq
  obtain ⟨_,le,ok⟩ := (g m).mono (power_mono (Semantics.RingOps.Word.right_le_cat_scale
    m.ind a (m.R.stream m.ind).sep) C)
  exact Emits.proof hq ok le

def BasicRate (W : List Nat) (C : Nat) (B : Fm) :=
  ∀ {m : Model} {A : Fm} {k : Nat} {p t q : m.R.Word}, Data W k A p t → B.len ≤ k →
    (m.R.stream m.ind).member p (m.R.word (word B)) → Good (labels m) q →
    Emits (labels m) C q (m.R.word (word B)) (tableLift checker t (m.R.word (word B)))

theorem basic_single (hw : 0 ∉ W) (hb : B ∈ base) : ∃ C, BasicRate W C B := by
  obtain ⟨C,e⟩ := fixed_emit (basic_provable hw hb)
  refine ⟨C,?_⟩
  intro m A k p t q h hk hp hq
  rw [tableLift_standard checker _ h.checked.2.1 (final_lookup h.checked h.full B hk hp)]
  exact e hq

private theorem basic_family (hw : 0 ∉ W) (bs : List Fm) (sub : ∀ B ∈ bs, B ∈ base) :
    ∃ C, ∀ B ∈ bs, BasicRate W C B := by
  induction bs with
  | nil => exact ⟨0,by simp⟩
  | cons b bs ih =>
    obtain ⟨i,hi⟩ := basic_single hw (sub b (by simp))
    obtain ⟨j,hj⟩ := ih (fun B hb => sub _ (List.mem_cons_of_mem _ hb))
    refine ⟨max i j,?_⟩
    intro B hb m A k p t q h hk hp hq
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (hi h hk hp hq).raise (Nat.le_max_left _ _)
    · exact (hj B hb h hk hp hq).raise (Nat.le_max_right _ _)

theorem basic_rate (hw : 0 ∉ W) : ∃ C, ∀ B ∈ base, BasicRate W C B :=
  basic_family hw base (fun _ hb => hb)

def baseDepth : Nat := (base.map Form.len).sum

theorem base_length (hb : B ∈ base) : B.len ≤ baseDepth := by
  have aux (bs : List Fm) (h : B ∈ bs) : B.len ≤ (bs.map Form.len).sum := by
    induction bs with
    | nil => simp at h
    | cons b bs ih =>
      simp only [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  exact aux _ hb

theorem basic_emit (rates : ∀ B ∈ base, BasicRate W C B)
    (h : Data W k A p t) (hk : baseDepth ≤ k)
    (ha : (m.R.stream m.ind).member p a) (hb : ∃ B ∈ base, a = m.R.word (word B))
    (hq : Good (labels m) q) :
    Emits (labels m) C q a (tableLift checker t a) := by
  obtain ⟨B,hb,rfl⟩ := hb
  exact rates B hb h (Nat.le_trans (base_length hb) hk) ha hq

end SIT.NodeLayout
