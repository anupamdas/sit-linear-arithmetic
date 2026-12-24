import SIT.ParamNum
import SIT.ParamPred

/-!
# Uniform definitions with packed words

A word is represented by its scale and raw payload, both arbitrary
elements of the model. Quantification over words binds these two
elements and tests the radix and strict bounds in the model.
-/

namespace SIT.Param

open Semantics Form

abbrev WFun (Γ : Ctx) := ∀ m, Γ.X m → m.R.Word

structure WNum (Γ : Ctx) (f : WFun Γ) : Prop where
  scale : Num Γ (fun m x => (f m x).scale)
  raw : Num Γ (fun m x => (f m x).raw)

variable {Γ Δ : Ctx} {r : Proj Δ Γ} {a b : Fun Γ} {f g : WFun Γ}

theorem WNum.lift (h : WNum Γ f) (e : Ext Δ Γ r) : WNum Δ (fun m x => f m (r m x)) :=
  ⟨h.scale.lift e, h.raw.lift e⟩

theorem WNum.code (h : WNum Γ f) : Num Γ (fun m x => (f m x).code) :=
  h.raw.add h.scale

theorem WNum.cat (h : WNum Γ f) (k : WNum Γ g) :
    WNum Γ (fun m x => (m.R.stream m.ind).cat (f m x) (g m x)) :=
  ⟨h.scale.mul k.scale, h.raw.add (h.scale.mul k.raw)⟩

theorem WNum.eq (h : WNum Γ f) (k : WNum Γ g) :
    Pred Γ (fun m x => f m x = g m x) :=
  (h.code.eq k.code).congr (fun m _ =>
    ⟨RingOps.Word.code_inj m.ind, congrArg RingOps.Word.code⟩)

theorem WNum.empty (Γ : Ctx) : WNum Γ (fun m _ => (m.R.stream m.ind).empty) :=
  ⟨Num.const Γ 1, Num.const Γ 0⟩

theorem WNum.sep (Γ : Ctx) : WNum Γ (fun m _ => (m.R.stream m.ind).sep) :=
  ⟨Num.const Γ 16, Num.const Γ 13⟩

theorem Num.dvd (ha : Num Γ a) (hb : Num Γ b) :
    Pred Γ (fun m x => m.R.Dvd (a m x) (b m x)) := by
  unfold RingOps.Dvd
  apply Pred.ex
  intro Δ r e y hy
  exact ((ha.lift e).mul hy).eq (hb.lift e)

theorem Num.pow (ha : Num Γ a) : Pred Γ (fun m x => m.R.Pow (a m x)) := by
  unfold RingOps.Pow
  refine (ha.ne (Num.const Γ 0)).and ?_
  apply Pred.all
  intro Δ r e y hy
  exact (hy.dvd (ha.lift e)).imp ((hy.eq (Num.const Δ 1)).or ((Num.const Δ 2).dvd hy))

theorem Num.radix (ha : Num Γ a) : Pred Γ (fun m x => m.R.Radix (a m x)) := by
  unfold RingOps.Radix
  refine ha.pow.and ?_
  apply Pred.ex
  intro Δ r e y hy
  exact (ha.lift e).eq ((Num.const Δ 1).add ((Num.const Δ 15).mul hy))

/-- The names are unchanged when restricting a context to a predicate. -/
private def Ctx.narrow (Γ : Ctx) (guard : Rel Γ) : Ctx where
  X m := {x : Γ.X m // guard m x}
  names := Γ.names
  sat m σ x := Γ.sat m σ x.val
  localize h e := Γ.localize h e

private theorem Ctx.extNarrow (Γ : Ctx) (guard : Rel Γ) :
    Ext (Γ.narrow guard) Γ (fun _ x => x.val) :=
  ⟨fun _ h => h, fun h => h⟩

private theorem Pred.within {guard : Rel Γ} (hg : Pred Γ guard)
    {p : ∀ m x, guard m x → Prop}
    (hp : Pred (Γ.narrow guard) (fun m x => p m x.val x.property)) :
    Pred Γ (fun m x => ∃ h : guard m x, p m x h) := by
  obtain ⟨A,aw,af,ac⟩ := hg
  obtain ⟨B,bw,bf,bc⟩ := hp
  refine ⟨conj A B, ⟨aw,bw⟩, fun i hi => ⟨af _ hi,bf _ hi⟩, ?_⟩
  intro m σ x hx
  rw [Str.sat_conj, ac m σ x hx]
  constructor
  · exact fun h => ⟨h.1, (bc m σ ⟨x,h.1⟩ hx).mp h.2⟩
  · rintro ⟨e,h⟩
    exact ⟨e, (bc m σ ⟨x,e⟩ hx).mpr h⟩

theorem Pred.exWord {p : ∀ m, Γ.X m → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
      ∀ {a : WFun Δ}, WNum Δ a → Pred Δ (fun m x => p m (r m x) (a m x))) :
    Pred Γ (fun m x => ∃ i, p m x i) := by
  have hw : Pred Γ (fun m x => ∃ s v : m.D,
      ∃ h : m.R.Radix s ∧ m.R.LT v s, p m x ⟨s, v, h.1, h.2⟩) := by
    apply Pred.ex
    intro Θ r e a ha
    apply Pred.ex
    intro Δ u d b hb
    have hs := ha.lift d
    have guard := hs.radix.and (hb.lt hs)
    apply Pred.within guard
    have k := Δ.extNarrow (fun m x => m.R.Radix (a m (u m x)) ∧ m.R.LT (b m x) (a m (u m x)))
    exact hp ((e.comp d).comp k) ⟨hs.lift k, hb.lift k⟩
  apply hw.congr
  intro m x
  constructor
  · rintro ⟨s,v,h,t⟩
    exact ⟨⟨s,v,h.1,h.2⟩,t⟩
  · rintro ⟨w,t⟩
    exact ⟨w.scale,w.raw,⟨w.radix,w.small⟩,t⟩

theorem Pred.allWord {p : ∀ m, Γ.X m → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
      ∀ {a : WFun Δ}, WNum Δ a → Pred Δ (fun m x => p m (r m x) (a m x))) :
    Pred Γ (fun m x => ∀ i, p m x i) :=
  (Pred.exWord (p := fun m x i => ¬ p m x i) (by intro Δ r e a h; exact (hp e h).neg)).neg.congr
    (by intro m x; simp)

end SIT.Param
