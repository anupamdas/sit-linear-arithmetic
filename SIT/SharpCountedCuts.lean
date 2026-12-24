import SIT.SharpCounted

/-! # Every factor of a word with three tables is itself counted -/
namespace SIT.Sharp.Counted
open FragDef FragCheck.Pattern
variable {m : World} {Γ : Ctx m.D} {w p : WFn m.h Γ}
    {F : Γ.X → m.R.Word → m.R.Word → Prop}

theorem cut (hw : Counted m Γ w)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn m.h Δ},
      Counted m Δ u → Counted m Δ v → Pred m.O Δ (fun x => F (r x) (u x) (v x))) :
    Pred m.O Γ (fun x => ∃ u v, w x = u ⋄ v ∧ F x u v) := by
  refine (hw.toWordDef.cut (F := fun x u v => w x = u ⋄ v ∧ F x u v) ?_).congr ?_
  · intro Δ r e u v hu hv
    let P := fun y => w (r y) = u y ⋄ v y
    have defn : Pred m.O Δ P := (hw.toWordDef.lift e).eq (hu.cat hv)
    apply defn.guard
    let i := Δ.subExt P
    have h := hw.lift (e.comp i)
    have l := hu.lift i
    have r := hv.lift i
    have cut := fun y : (Δ.sub P).X => y.property
    exact hf (e.comp i) (h.left l cut) (h.right l r cut)
  intro x
  simp [and_self_left]

theorem eachCut (hw : Counted m Γ w)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn m.h Δ},
      Counted m Δ u → Counted m Δ v → Pred m.O Δ (fun x => F (r x) (u x) (v x))) :
    Pred m.O Γ (fun x => ∀ u v, w x = u ⋄ v → F x u v) :=
  (hw.cut (F := fun x u v => ¬ F x u v)
    (fun {_ _} e {_ _} hu hv => (hf e hu hv).neg)).neg.congr (fun _ => by simp)

theorem subword (hw : Counted m Γ w)
    {G : Γ.X → m.R.Word → m.R.Word → m.R.Word → Prop}
    (hg : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a v : WFn m.h Δ},
      Counted m Δ u → Counted m Δ a → Counted m Δ v →
        Pred m.O Δ (fun x => G (r x) (u x) (a x) (v x))) :
    Pred m.O Γ (fun x => ∃ u a v, w x = (u ⋄ a) ⋄ v ∧ G x u a v) := by
  refine (hw.cut (F := fun x b v => ∃ u a, b = u ⋄ a ∧ G x u a v) ?_).congr ?_
  · intro Δ r e b v hb hv
    apply hb.cut (F := fun x u a => G (r x) u a (v x))
    intro Θ s d u a hu ha
    exact hg (e.comp d) hu ha (hv.lift d)
  · intro x
    constructor
    · rintro ⟨_,v,h,u,a,rfl,g⟩
      exact ⟨u,a,v,h,g⟩
    · rintro ⟨u,a,v,h,g⟩
      exact ⟨_,v,h,u,a,rfl,g⟩

theorem factor (hp : Counted m Γ w)
    {P : Γ.X → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn m.h Δ},
      Counted m Δ a → Pred m.O Δ (fun x => P (r x) (a x))) :
    Pred m.O Γ (fun x => ∃ a, Occurs m.stream a (w x) ∧ P x a) := by
  refine (hp.subword (G := fun x _ a _ => P x a)
    (fun {_ _} e {_ _ _} _ ha _ => hf e ha)).congr ?_
  intro x
  constructor
  · rintro ⟨l,a,r,he,hf⟩
    exact ⟨a,⟨l,r,he.trans (m.stream.assoc _ _ _)⟩,hf⟩
  · rintro ⟨a,⟨l,r,he⟩,hf⟩
    exact ⟨l,a,r,he.trans (m.stream.assoc _ _ _).symm,hf⟩

theorem allPref (hp : Counted m Γ p) {P : Γ.X → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      Counted m Δ u → Pred m.O Δ (fun x => P (r x) (u x))) :
    Pred m.O Γ (fun x => ∀ u, Pref u (p x) → P x u) := by
  refine (hp.eachCut (F := fun x u _ => P x u)
    (by intro Δ r e u v hu _; exact hf e hu)).congr ?_
  intro x
  exact ⟨fun h u ⟨v,e⟩ => h u v e,fun h u v e => h u ⟨v,e⟩⟩

theorem eachSegment (hp : Counted m Γ p)
    {F : Γ.X → m.R.Word → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a : WFn m.h Δ},
      Counted m Δ u → Counted m Δ a → Pred m.O Δ (fun x => F (r x) (u x) (a x))) :
    Pred m.O Γ (fun x => ∀ u a, m.stream.segment (p x) u a → F x u a) := by
  refine (hp.subword (G := fun x u a _ =>
    m.stream.segment (p x) u a ∧ ¬F x u a) ?_).neg.congr ?_
  · intro Δ r e u a v hu ha _
    exact ((hp.toWordDef.lift e).segment hu.toWordDef ha.toWordDef).and (hf e hu ha).neg
  · intro x
    constructor
    · intro n u a g
      obtain ⟨v,hv⟩ := g.2.2
      rw [m.stream.assoc] at hv
      exact Classical.byContradiction (fun k => n ⟨u,a,_,hv,g,k⟩)
    · rintro h ⟨u,a,_,_,g,k⟩
      exact k (h u a g)

end SIT.Sharp.Counted
