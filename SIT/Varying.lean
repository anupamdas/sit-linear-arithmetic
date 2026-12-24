import SIT.UniformLines

/-!
# A bounded checker with parameter-dependent classifiers

The parameters are common to every line of a proof.
-/

namespace SIT.UniformB
open Semantics.RingOps
open Param (Model Ctx Ext Proj Rel Fun WFun Family)

/-- Boundedness of all the label tests in contexts extending a common
    set of named parameters (for example, constants and a storage cap). -/
structure Varying (Γ : Ctx) (L : ∀ m, Γ.X m → Lines.Labels m.R.Word) : Prop where
  k : Constants Γ
  impTag : WNum Γ (fun m x => (L m x).impTag)
  allTag : WNum Γ (fun m x => (L m x).allTag)
  form : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {f : WFun Δ},
    WNum Δ f → Pred Δ (fun m x => (L m (ρ m x)).form (f m x))
  ax : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {f : WFun Δ},
    WNum Δ f → Pred Δ (fun m x => (L m (ρ m x)).ax (f m x))
  name : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {f : WFun Δ},
    WNum Δ f → Pred Δ (fun m x => (L m (ρ m x)).name (f m x))

variable {Γ Δ : Ctx} {p r a : WFun Γ} {L : ∀ m, Γ.X m → Lines.Labels m.R.Word}

theorem Varying.lift (h : Varying Γ L) {ρ : Proj Δ Γ} (e : Ext Δ Γ ρ) :
    Varying Δ (fun m x => L m (ρ m x)) :=
  ⟨h.k.lift e, h.impTag.lift e, h.allTag.lift e, fun {_ _} f {_} hw => h.form (e.comp f) hw,
    fun {_ _} f {_} hw => h.ax (e.comp f) hw, fun {_ _} f {_} hw => h.name (e.comp f) hw⟩

theorem Varying.ok (h : Varying Γ L) (hr : WNum Γ r) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).ok (L m x) (r m x) (a m x)) := by
  unfold Lines.Stream.ok
  refine (h.form (idExt Γ) ha).and ((h.ax (idExt Γ) ha).or (Pred.or ?_ ?_))
  · refine Pred.congr ?_ (fun m x => Word.mp_iff m.ind (L m x) (r m x) (a m x))
    apply Pred.exWord3 h.k hr.scale
    intro Δ ρ e u t b hu ht hb
    have k := h.k.lift e
    exact ((hr.lift e).member hu k).and (((hr.lift e).member hb k).and
      ((ht.cat hu (ha.lift e)).and (hb.cat (h.impTag.lift e) ht)))
  · refine Pred.congr ?_ (fun m x => Word.gen_iff m.ind (L m x) (r m x) (a m x))
    apply Pred.exWord3 h.k ha.scale
    intro Δ ρ e v u t hv hu ht
    exact (h.name e hv).and (((hr.lift e).member hu (h.k.lift e)).and
      ((ht.cat hv hu).and ((ha.lift e).cat (h.allTag.lift e) ht)))

theorem Varying.good (h : Varying Γ L) (hp : WNum Γ p) :
    Pred Γ (fun m x => (m.R.stream m.ind).good ((m.R.stream m.ind).ok (L m x)) (p m x)) := by
  refine Pred.congr ?_ (fun m x => Word.good_iff m.ind (L m x) (p m x))
  refine (hp.breakAt h.k).and ?_
  apply Pred.allWord h.k hp.scale
  intro Δ ρ e r hr
  apply Pred.allWord (h.k.lift e) (hp.scale.lift e)
  intro Θ π f a ha
  have g := e.comp f
  exact ((hp.lift g).segment (hr.lift f) ha (h.k.lift g)).imp
    ((h.lift g).ok (hr.lift f) ha)

theorem Varying.accept (h : Varying Γ L) (hp : WNum Γ p) (ha : WNum Γ a) :
    Pred Γ (fun m x => (m.R.stream m.ind).accept (L m x) (p m x) (a m x)) := by
  unfold Lines.Stream.accept
  refine (h.good hp).and ((ha.clean h.k).and ?_)
  refine Pred.congr ?_ (fun m x => Word.last_iff m.ind (p m x) (a m x))
  apply Pred.exWord2 h.k hp.scale
  intro Δ ρ e r t hr ht
  have k := h.k.lift e
  exact (hr.breakAt k).and ((ht.cat hr (ha.lift e)).and ((hp.lift e).cat ht k.sep))

theorem Varying.acceptCode (h : Varying Γ L) {p a : Fun Γ} (hp : Num Γ p) (ha : Num Γ a) :
    Pred Γ (fun m x => ∃ w z : m.R.Word, w.code = p m x ∧ z.code = a m x ∧
      (m.R.stream m.ind).accept (L m x) w z) := by
  refine Pred.congr (Pred.decode h.k hp
    (q := fun m x w => ∃ z : m.R.Word, z.code = a m x ∧
      (m.R.stream m.ind).accept (L m x) w z) ?_) ?_
  · intro Δ ρ e w hw
    apply Pred.decode (h.k.lift e) (ha.lift e)
    intro Θ π f z hz
    exact (h.lift (e.comp f)).accept (hw.lift f) hz
  · intro m x
    exact ⟨fun ⟨w,hw,z,hz,h⟩ => ⟨w,z,hw,hz,h⟩,fun ⟨w,z,hw,hz,h⟩ => ⟨w,hw,z,hz,h⟩⟩

end SIT.UniformB
