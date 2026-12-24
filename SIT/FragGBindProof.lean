import SIT.FragGBindSem
import SIT.FragNodeFallback
import SIT.FragCalcNameNodes

/-! # Positive-rank and matrix certificates for an inspected binder -/
namespace SIT.FragNode.GBind
open Equation Form Semantics Words FragScan FragPositive FragCheck FragMatrixScan
open Pass FragPresentation FragLengthGraph
open FragScan.Grammar (tallies)
open FragTable (Model)
open Patterns (chain)
noncomputable section
variable {m : Model} {U : P → m.D → Prop} {σ : Val m.D} {t : Tree} {act : ActiveTest}
    {x a b g : m.R.Word} {i : Nat} {r : Request}

theorem build (guard : Guard lengthF x g) (ha : tallies.form m a)
    (hb : tallies.form m b) (e : b = m.R.word [.imp] ⋄ g ⋄ a)
    (hr : guarded r) (rank : criterion i (rankReq i r) m a)
    (extras : ∀ j ∈ extras r, criterion i j m b) :
    criterion i r m (m.R.word [.all] ⋄ x ⋄ b) := by
  have h := tallies.form_all guard.1.1 hb
  have hold (k : Nat) (s : Bool) (u : Guarded.holds m lengthF k s a) :
      Guarded.holds m lengthF k s (m.R.word [.all] ⋄ x ⋄ b) :=
    (Guarded.all h guard.1.1 lengthF k s).mpr ⟨g,a,e,GuardMark.guard_form guard,guard,ha,u⟩
  cases r with
  | form | well | absent => cases hr
  | sign k s => exact hold k s rank
  | matrix =>
    refine ⟨h,?_,?_,hold i true rank⟩
    · exact (WellBounds.tag (by decide)).mpr ((WellBounds.cat_iff (Closed.name guard.1.1)).mpr
        ⟨WellBounds.name guard.1.1,extras .well (by simp [GBind.extras])⟩)
    · exact (Laws.all guard.1.1 hb.scan).absent_iff.mpr
        ⟨guard.1.2.1,extras .absent (by simp [GBind.extras])⟩

theorem raw_wf : raw.WF := ⟨(Aux.wf_embed _).mpr (ctor .all).wf,trivial,trivial⟩

private theorem lit_wf (j : P) (s : List Tok) : (literal j s).WF :=
  ⟨trivial,(Aux.wf_embed _).mpr (Numeral.wf ..)⟩

theorem eq_wf (act : ActiveTest) (t : Tree) : (equation act t).WF := by
  cases t with
  | input j => exact NodeCert.cert_wf act.wf (fun _ => trivial)
  | lit j => exact lit_wf _ _
  | fixed => rw [equation]; exact lit_wf _ _
  | one d _ => exact ⟨trivial,(Aux.wf_embed _).mpr (ctor1 d).wf,trivial⟩
  | two d _ _ => exact ⟨trivial,(Aux.wf_embed _).mpr (ctor d).wf,trivial,trivial⟩
  | three d _ _ _ => exact ⟨trivial,(Aux.wf_embed _).mpr (ctor3 d).wf,trivial,trivial,trivial⟩

theorem test_wf (i : Nat) (r : Request) : (test i r).WF :=
  (classifies i r).symm ▸ (classifier i r).wf

private theorem premises_wf {A : F} (h : A ∈ inputs act i t r) : A.WF := by
  simp only [inputs,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at h
  rcases h with (((rfl|rfl|rfl|rfl|rfl)|⟨j,_,rfl⟩)|⟨j,_,rfl⟩)|⟨j,_,rfl⟩
  · exact NodeCert.cert_wf act.wf (fun _ => trivial)
  · exact NodeCert.cert_wf isForm.wf (fun _ => trivial)
  · exact NodeCert.cert_wf isForm.wf (fun _ => trivial)
  · exact NodeCert.cert_wf (test_wf ..) (fun _ => trivial)
  · exact ⟨trivial,(Aux.wf_embed _).mpr (ctor .imp).wf,trivial,trivial⟩
  · exact NodeCert.cert_wf (test_wf ..) (fun _ => trivial)
  · exact ⟨trivial,trivial⟩
  · exact eq_wf _ _

private theorem chain_wf {l : List F} {a : F} (hl : ∀ z ∈ l, z.WF) (ha : a.WF) :
    (chain l a).WF := by
  induction l with
  | nil => exact ha
  | cons x xs ih =>
    exact ⟨hl _ (List.mem_cons_self ..),ih (fun z hz => hl _ (List.mem_cons_of_mem _ hz))⟩

private theorem chain_sem {D : Type} {M : Str D} {U : P → D → Prop} {σ : Val D}
    {l : List F} {a : F}
    (h : (∀ z ∈ l, Aux.sat M U σ z) → Aux.sat M U σ a) :
    Aux.sat M U σ (chain l a) := by
  induction l with
  | nil => exact h (by simp)
  | cons x xs ih =>
    intro hx
    apply ih
    intro g
    apply h
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hm
    · exact hx
    · exact g _ hm

private theorem criterion_at {Q : Request} {p : P}
    (h : Aux.sat m.M U σ (NodeCert.cert (test i Q) (hole p)))
    (ha : U p a.code) : criterion i Q m a := by
  rw [classifies] at h
  have s := (sat_cert (m := m) U σ (classifier i Q)
    (A := hole p) (p := U p) (fun _ _ => Iff.rfl)).mp h
  obtain ⟨v,e,hv⟩ := (s.2 _ ha).1
  exact FragWord.Word.code_inj m.ind e ▸ hv

theorem proof (hi : 1 ≤ i) (act : ActiveTest) (ht : t ∈ patterns) (hr : guarded r) :
    FragCalc.Provable (T i).allowed (T i).axioms (chain (inputs act i t r) (target i r)) := by
  have wf (j) : ((fol P).atVar 0 raw j).WF := by
    unfold Logic.atVar
    split
    · exact raw_wf
    · exact ⟨trivial,raw_wf⟩
  refine complete_aux (chain_wf (fun _ h => premises_wf h) (NodeCert.cert_wf (test_wf ..) wf)) ?_
  intro D R H U σ
  let m := words H hi
  apply chain_sem
  intro hs
  have fst := hs _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_self ..))))
  obtain ⟨x,hx,ex⟩ := extract ((sat_cert (m := m) U σ act
    (A := hole binderKey) (p := U binderKey) (fun _ _ => Iff.rfl)).mp fst)
  have rest (j : F) (h : j ∈ [NodeCert.cert isForm.body (hole tailKey),
      NodeCert.cert isForm.body (hole body),NodeCert.cert (test i (rankReq i r)) (hole body),
      eq2 .imp tailKey (key t) body]) := hs j (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_of_mem _ h))))
  obtain ⟨b,hb,eb⟩ := extract ((sat_cert (m := m) U σ isForm
    (A := hole tailKey) (p := U tailKey) (fun _ _ => Iff.rfl)).mp
      (rest _ (List.mem_cons_self ..)))
  have imp := rest (eq2 .imp tailKey (key t) body) (by simp)
  obtain ⟨g,a,e,ug,ua⟩ := (raw2_sat (m := m) .imp _ _).mp
    (imp b.code ((eb _).mpr rfl))
  have guard := semantic_guard (m := m) (U := U) (σ := σ) (act := act) ht
    (fun s h => hs _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,h,rfl⟩)))
    (fun j hj ne => hs _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,by simp [ne]⟩,rfl⟩)))) hx ex ug
  have ha : tallies.form m a := criterion_at (m := m) (i := i) (Q := .form)
    (rest _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) ua
  have rk := criterion_at (m := m) (i := i) (Q := rankReq i r)
    (rest _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) ua
  have out := build guard ha hb (FragWord.Word.code_inj m.ind e).symm hr rk (by
    intro j hj
    exact criterion_at (m := m) (hs _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩))))) ((eb _).mpr rfl))
  let z := m.R.word [.all] ⋄ x ⋄ b
  have v (τ : Val m.D) : Aux.sat m.M U τ raw ↔ τ 0 = z.code := by
    rw [raw,raw2_sat]
    constructor
    · rintro ⟨u,w,e,hu,hw⟩
      rw [FragWord.Word.code_inj m.ind ((ex _).mp hu),FragWord.Word.code_inj m.ind ((eb _).mp hw)] at e
      exact e.symm
    · exact fun e => ⟨x,b,e.symm,(ex _).mpr rfl,(eb _).mpr rfl⟩
  have argSem (τ : Val m.D) (j) :
      Aux.sat m.M U τ ((fol P).atVar 0 raw j) ↔ τ j = z.code := by
    unfold Logic.atVar
    split
    · next h => rw [h]; exact v τ
    · next h => simp [fol,Aux.sat,Str.atomic,Form.eq,h,v]
  rw [target,classifies]
  exact (sat_cert (m := m) U σ (classifier i r) (p := fun y => y = z.code) argSem).mpr
    ⟨⟨_,rfl⟩,fun _ h => ⟨⟨_,h.symm,out⟩,fun _ k => h.trans k.symm⟩⟩
end
end SIT.FragNode.GBind
