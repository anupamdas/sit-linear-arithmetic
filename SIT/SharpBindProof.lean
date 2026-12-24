import SIT.SharpBindSem

/-!
# Guarded matrix certificates at rank zero, including MSP

Four leading premises provide the binder, its tail, its matrix
body, and the equation for the implication. The other premises
are the finitely many local guard equations and comparisons.
-/
namespace SIT.Sharp.Node.Bind
open Form Semantics Words Grammar FragLengthGraph
open Patterns (chain)
noncomputable section
variable {m : World} {t : Tree}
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

private theorem fresh_embed {a : Fm} {j : Nat} (h : a.Fresh j) : (a.embed : F).Fresh j := by
  unfold embed
  induction a with
  | hole i => cases i
  | all _ _ ih => exact Or.imp_right ih h
  | bd _ _ _ ih => exact ⟨h.1,Or.imp_right ih h.2⟩
  | _ => simp_all [subst,Fresh]

theorem raw_fresh {k : Nat} (hk : k ≠ 0) : raw.Fresh k := by
  by_cases h : k = 2
  · exact Or.inl h
  by_cases g : k = 3
  · exact Or.inr (Or.inl g)
  exact Or.inr (Or.inr ⟨fresh_embed ((ctor .all).fresh _ (by simp [hk,h,g])),h,g⟩)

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

private theorem premises_wf {A : F} (h : A ∈ inputs t) : A.WF := by
  simp only [inputs,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at h
  rcases h with ((rfl|rfl|rfl|rfl)|⟨j,_,rfl⟩)|⟨j,_,rfl⟩
  · exact Field.wf ..
  · exact Field.wf ..
  · exact Field.wf ..
  · exact ⟨trivial,(Aux.wf_embed _).mpr (ctor .imp).wf,trivial,trivial⟩
  · exact ⟨trivial,trivial⟩
  · exact eq_wf _ _

theorem proof (ht : t ∈ patterns) :
    FragCalc.Provable T0.allowed T0.axioms (chain (inputs t) target) := by
  refine Ordinary.complete_aux (chain_wf (fun _ h => premises_wf h)
    (Field.wf_fact _ raw_wf)) ?_
  intro m U σ
  apply chain_sem
  intro hs
  have main (A) (h : A ∈ [Field.active.atLetter binderKey,Field.formula.atLetter tailKey,
      Field.matrix.atLetter body,eq2 .imp tailKey (key t) body]) :=
    hs A (List.mem_append_left _ (List.mem_append_left _ h))
  obtain ⟨x,hx,ex⟩ := ((Field.active.sat (m := m) U σ binderKey).mp
    (main _ (by simp))).extract
  obtain ⟨b,_,eb⟩ := ((Field.formula.sat (m := m) U σ tailKey).mp
    (main _ (by simp))).extract
  have matrix := (Field.matrix.sat (m := m) U σ body).mp (main _ (by simp))
  have tail := main (eq2 .imp tailKey (key t) body) (by simp)
  obtain ⟨g,a,e,hg,ha⟩ := (raw2_sat (m := m) .imp _ _).mp (tail b.code ((eb _).mpr rfl))
  have actual := matrix.valid ha
  have guard : Syntax.Guard lengthF x g := by
    apply semantic_guard (m := m) (U := U) (σ := σ) (act := Field.active.judge) ht _ _ hx ex hg
    · intro u hu
      exact hs _ (List.mem_append_right _ (List.mem_map_of_mem hu))
    · intro j hj ne
      exact hs _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,by simp [ne]⟩))))
  have valid : Field.matrix.valid m (m.R.word [.all] ⋄ x ⋄ b) := by
    rw [← FragWord.Word.code_inj m.ind e]
    exact (Syntax.matrix_bind FragU.cleanLength hx.1 (Syntax.guard_form guard) actual.1).mpr
      ⟨guard,actual⟩
  apply Field.sat_fact _ σ valid
  intro τ
  rw [raw,raw2_sat]
  constructor
  · rintro ⟨a,b',eq,p,r⟩
    rw [FragWord.Word.code_inj m.ind ((ex _).mp p),FragWord.Word.code_inj m.ind ((eb _).mp r)] at eq
    exact eq.symm
  · exact fun h => ⟨_,_,h.symm,(ex _).mpr rfl,(eb _).mpr rfl⟩

structure Programs (W : List Nat) where
  rows : Tree → List F
  correct : ∀ t ∈ patterns, Syntax.Works (assumptions W t) (output W) (rows t)

theorem ready : Ready (fun W => Nonempty (Programs W)) := by
  obtain ⟨xs,h⟩ := Ready.list patterns (fun W t =>
      ∃ ds, Syntax.Works (assumptions W t) (output W) ds)
    (fun t ht => script binderKey _ _ _ raw_wf (fun _ => raw_fresh) (proof ht))
  refine ⟨xs,?_⟩
  intro W hw cover
  have c (t : Tree) : ∃ ds, t ∈ patterns → Syntax.Works (assumptions W t) (output W) ds := by
    by_cases ht : t ∈ patterns
    · obtain ⟨ds,k⟩ := h W hw cover t ht
      exact ⟨ds,fun _ => k⟩
    · exact ⟨[],fun h => (ht h).elim⟩
  exact ⟨⟨fun t => Classical.choose (c t),fun t => Classical.choose_spec (c t)⟩⟩

end
end SIT.Sharp.Node.Bind
