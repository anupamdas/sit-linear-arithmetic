import SIT.UniformWord
import SIT.LocalCat

/-! One formula for the bounded word operations across all arithmetic models. -/
namespace SIT.UniformB

open Semantics.RingOps
open Param (Model Ctx Ext Proj Rel Fun WFun)

variable {Γ : Ctx} {p a b r : WFun Γ}

theorem Pred.exWord2 (k : Constants Γ) {n : Fun Γ} (hn : Num Γ n)
    {q : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hq : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFun Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m x => q m (ρ m x) (u m x) (v m x))) :
    Pred Γ (fun m x => ∃ u : m.R.Word, m.M.le u.scale (n m x) ∧
      ∃ v : m.R.Word, m.M.le v.scale (n m x) ∧ q m x u v) := by
  apply Pred.exWord k hn
  intro Δ ρ e u hu
  apply Pred.exWord (k.lift e) (hn.lift e)
  intro Θ s f v hv
  exact hq (e.comp f) (hu.lift f) hv

theorem Pred.allWord (k : Constants Γ) {n : Fun Γ} (hn : Num Γ n)
    {q : ∀ m, Γ.X m → m.R.Word → Prop}
    (hq : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u : WFun Δ}, WNum Δ u →
        Pred Δ (fun m x => q m (ρ m x) (u m x))) :
    Pred Γ (fun m x => ∀ u : m.R.Word, m.M.le u.scale (n m x) → q m x u) :=
  (Pred.exWord k hn (p := fun m x u => ¬ q m x u)
    (by intro Δ ρ h u hu; exact (hq h hu).neg)).neg.congr (by intro m x; simp)

theorem WNum.cat (hp : WNum Γ p) (ha : WNum Γ a) (hb : WNum Γ b) :
    Pred Γ (fun m x => p m x = (m.R.stream m.ind).cat (a m x) (b m x)) := by
  refine Pred.congr ?_ (fun m x => Word.cat_iff m.ind (p m x) (a m x) (b m x))
  refine (ha.scale.mul hb.scale hp.scale).and ?_
  apply Pred.bex hp.raw
  intro Δ ρ e d hd
  exact ((ha.scale.lift e).mul (hb.raw.lift e) hd).and ((ha.raw.lift e).add hd (hp.raw.lift e))

theorem WNum.breakAt (hp : WNum Γ p) (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).breakAt (p m x)) := by
  refine Pred.congr ?_ (fun m x => Word.breakAt_iff m.ind (p m x))
  refine (hp.eq k.empty).or ?_
  apply Pred.exWord k hp.scale
  intro Δ ρ e t ht
  exact (hp.lift e).cat ht (k.lift e).sep

/-- Three word witnesses with a shared bound, available together in one context. -/
theorem Pred.exWord3 (k : Constants Γ) {n : Fun Γ} (hn : Num Γ n)
    {q : ∀ m, Γ.X m → m.R.Word → m.R.Word → m.R.Word → Prop}
    (hq : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v w : WFun Δ}, WNum Δ u → WNum Δ v → WNum Δ w →
        Pred Δ (fun m x => q m (ρ m x) (u m x) (v m x) (w m x))) :
    Pred Γ (fun m x => ∃ u : m.R.Word, m.M.le u.scale (n m x) ∧
      ∃ v : m.R.Word, m.M.le v.scale (n m x) ∧
      ∃ w : m.R.Word, m.M.le w.scale (n m x) ∧ q m x u v w) := by
  apply Pred.exWord k hn
  intro Δ ρ e u hu
  apply Pred.exWord (k.lift e) (hn.lift e)
  intro Θ s f v hv
  apply Pred.exWord (k.lift (e.comp f)) (hn.lift (e.comp f))
  intro Ω t g w hw
  exact hq ((e.comp f).comp g) (hu.lift (f.comp g)) (hv.lift g) hw

theorem WNum.clean (hp : WNum Γ p) (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).clean (p m x)) := by
  refine Pred.congr ?_ (fun m x => Word.clean_iff m.ind (p m x))
  apply Pred.neg
  apply Pred.exWord3 k hp.scale
  intro Δ ρ e u v w hu hv hw
  exact (hw.cat hu (k.lift e).sep).and ((hp.lift e).cat hw hv)

theorem WNum.segment (hp : WNum Γ p) (hr : WNum Γ r) (ha : WNum Γ a) (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).segment (p m x) (r m x) (a m x)) := by
  refine Pred.congr ?_ (fun m x => Word.segment_iff m.ind (p m x) (r m x) (a m x))
  refine (hr.breakAt k).and ((ha.clean k).and ?_)
  apply Pred.exWord3 k hp.scale
  intro Δ ρ e s t v hs ht hv
  exact (hs.cat (hr.lift e) (ha.lift e)).and
    ((ht.cat hs (k.lift e).sep).and ((hp.lift e).cat ht hv))

theorem WNum.member (hp : WNum Γ p) (ha : WNum Γ a) (k : Constants Γ) :
    Pred Γ (fun m x => (m.R.stream m.ind).member (p m x) (a m x)) := by
  refine Pred.congr ?_ (fun m x => Word.member_iff m.ind (p m x) (a m x))
  apply Pred.exWord k hp.scale
  intro Δ ρ e r hr
  exact (hp.lift e).segment hr (ha.lift e) (k.lift e)

end SIT.UniformB
