import SIT.WordParam
import SIT.Labels

/-!
# A uniformly definable proof check

Every word quantifier below is eliminated into a first-order
formula. The only inputs still needed from the syntax are the three
label predicates and the two constructor tags.
-/

namespace SIT.Param

abbrev Family := ∀ m : Model, Lines.Labels m.R.Word

structure Defined (L : Family) : Prop where
  form : ∀ {Γ : Ctx} {f : WFun Γ}, WNum Γ f → Pred Γ (fun m x => (L m).form (f m x))
  ax : ∀ {Γ : Ctx} {f : WFun Γ}, WNum Γ f → Pred Γ (fun m x => (L m).ax (f m x))
  name : ∀ {Γ : Ctx} {f : WFun Γ}, WNum Γ f → Pred Γ (fun m x => (L m).name (f m x))
  impTag : ∀ Γ, WNum Γ (fun m _ => (L m).impTag)
  allTag : ∀ Γ, WNum Γ (fun m _ => (L m).allTag)

variable {Γ : Ctx} {p r a : WFun Γ} {L : Family}

theorem WNum.breakAt (hp : WNum Γ p) :
    Pred Γ (fun m x => (m.R.stream m.ind).breakAt (p m x)) := by
  unfold Lines.Stream.breakAt
  apply Pred.or
  · exact hp.eq (WNum.empty Γ)
  · apply Pred.exWord
    intro Δ ρ hρ t ht
    exact (hp.lift hρ).eq (ht.cat (WNum.sep Δ))

theorem WNum.clean (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).clean (a m x)) := by
  unfold Lines.Stream.clean
  apply Pred.neg
  apply Pred.exWord
  intro Δ ρ hρ u hu
  apply Pred.exWord
  intro Θ π hπ v hv
  exact (ha.lift (hρ.comp hπ)).eq (((hu.lift hπ).cat (WNum.sep Θ)).cat hv)

theorem WNum.segment (hp : WNum Γ p) (hr : WNum Γ r) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).segment (p m x) (r m x) (a m x)) := by
  unfold Lines.Stream.segment
  refine hr.breakAt.and (ha.clean.and ?_)
  apply Pred.exWord
  intro Δ ρ hρ v hv
  exact (hp.lift hρ).eq ((((hr.cat ha).lift hρ).cat (WNum.sep Δ)).cat hv)

theorem WNum.member (hp : WNum Γ p) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).member (p m x) (a m x)) := by
  unfold Lines.Stream.member
  apply Pred.exWord
  intro Δ ρ hρ t ht
  exact (hp.lift hρ).segment ht (ha.lift hρ)

theorem Defined.ok (h : Defined L) (hr : WNum Γ r) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).ok (L m) (r m x) (a m x)) := by
  unfold Lines.Stream.ok
  refine (h.form ha).and ((h.ax ha).or (Pred.or ?_ ?_))
  · apply Pred.exWord
    intro Δ ρ hρ u hu
    exact ((hr.lift hρ).member hu).and
      ((hr.lift hρ).member ((h.impTag Δ).cat (hu.cat (ha.lift hρ))))
  · apply Pred.exWord
    intro Δ ρ hρ v hv
    apply Pred.exWord
    intro Θ π hπ u hu
    have hv' := hv.lift hπ
    exact (h.name hv').and (((hr.lift (hρ.comp hπ)).member hu).and
      ((ha.lift (hρ.comp hπ)).eq ((h.allTag Θ).cat (hv'.cat hu))))

theorem Defined.good (h : Defined L) (hp : WNum Γ p) :
    Pred Γ (fun m x => (m.R.stream m.ind).good ((m.R.stream m.ind).ok (L m)) (p m x)) := by
  unfold Lines.Stream.good
  refine hp.breakAt.and ?_
  apply Pred.allWord
  intro Δ ρ hρ t ht
  apply Pred.allWord
  intro Θ π hπ u hu
  exact ((hp.lift (hρ.comp hπ)).segment (ht.lift hπ) hu).imp (h.ok (ht.lift hπ) hu)

/-- Check all lines and require that the final complete line is a. -/
theorem Defined.accept (h : Defined L) (hp : WNum Γ p) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).accept (L m) (p m x) (a m x)) := by
  unfold Lines.Stream.accept
  refine (h.good hp).and (ha.clean.and ?_)
  apply Pred.exWord
  intro Δ ρ hρ t ht
  exact ht.breakAt.and ((hp.lift hρ).eq ((ht.cat (ha.lift hρ)).cat (WNum.sep Δ)))

/-- The interface when both inputs are arithmetic codes. -/
theorem Defined.acceptCode (h : Defined L) {p a : Fun Γ} (hp : Num Γ p) (ha : Num Γ a) :
    Pred Γ (fun m x => ∃ w z : m.R.Word, w.code = p m x ∧ z.code = a m x ∧
      (m.R.stream m.ind).accept (L m) w z) := by
  apply Pred.exWord
  intro Δ ρ hρ w hw
  apply Pred.exWord
  intro Θ π hπ z hz
  have hw' := hw.lift hπ
  exact (hw'.code.eq (hp.lift (hρ.comp hπ))).and
    ((hz.code.eq (ha.lift (hρ.comp hπ))).and (h.accept hw' hz))

end SIT.Param
