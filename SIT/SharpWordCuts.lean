import SIT.SharpWordDef

/-! # Eliminating word cuts in sharp formulas by two position variables -/
namespace SIT.Sharp.WordDef
open Semantics FragBuss FragDef FragCheck.Pattern
variable {m : World} {Γ : Ctx m.D}
    {w u v : WFn m.h Γ} {a b : Fn Γ}
    {F : Γ.X → m.R.Word → m.R.Word → Prop}

theorem atCut (hw : WordDef m Γ w) (ha : Num m.O Γ a) (hb : Num m.O Γ b)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn m.h Δ},
      WordDef m Δ u → WordDef m Δ v → Pred m.O Δ (fun x => F (r x) (u x) (v x))) :
    Pred m.O Γ (fun x => m.R.addFn (a x) (b x) = m.h.size (w x) ∧
      ∃ u v, w x = u ⋄ v ∧ m.h.size u = a x ∧ F x u v) := by
  let P (x : Γ.X) := m.R.addFn (a x) (b x) = m.h.size (w x)
  let Δ := Γ.sub P
  let e := Γ.subExt P
  apply ((Num.radd m.h ha hb).eqS hw.size).guard
  have witness (x : Δ.X) : ∃ u v, w x.val = u ⋄ v ∧
      m.h.size u = a x.val ∧ m.h.size v = b x.val := by
    have le : m.O.le (a x.val) (m.h.size (w x.val)) := (m.R.le_iff ..).mpr ⟨_,x.property⟩
    obtain ⟨u,v,f,g⟩ := size_cut _ le
    have t := x.property
    unfold P at t
    rw [f,size_cat,g] at t
    exact ⟨u,v,f,g,m.R.add_left_cancel t.symm⟩
  let p : WFn m.h Δ := fun x => (witness x).choose
  let q : WFn m.h Δ := fun x => (witness x).choose_spec.choose
  have h (x : Δ.X) : w x.val = p x ⋄ q x ∧ m.h.size (p x) = a x.val ∧
      m.h.size (q x) = b x.val := (witness x).choose_spec.choose_spec
  have hp : WordDef m Δ p :=
    (hw.lift e).extract (Num.emb m.h Δ 0) (ha.lift e) fun x =>
      ⟨⟨m.stream.empty,q x,(h x).1.trans (m.stream.leftId _).symm,size_empty _⟩,(h x).2.1⟩
  have hq : WordDef m Δ q :=
    (hw.lift e).extract (ha.lift e) (hb.lift e) fun x =>
      ⟨⟨p x,m.stream.empty,by
        rw [show q x ⋄ m.stream.empty = q x from m.stream.rightId _]
        exact (h x).1,(h x).2.1⟩,(h x).2.2⟩
  refine (hf e hp hq).congr ?_
  intro x
  refine ⟨fun g => ⟨p x,q x,(h x).1,(h x).2.1,g⟩,?_⟩
  rintro ⟨u,v,eq,len,g⟩
  obtain ⟨e₁,e₂⟩ := FragWord.Word.same_cut m.ind (eq.symm.trans (h x).1)
    ((size_eq u (p x)).mp (len.trans (h x).2.1.symm))
  exact e₁ ▸ e₂ ▸ g

theorem cut (hw : WordDef m Γ w)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn m.h Δ},
      WordDef m Δ u → WordDef m Δ v → Pred m.O Δ (fun x => F (r x) (u x) (v x))) :
    Pred m.O Γ (fun x => ∃ u v, w x = u ⋄ v ∧ F x u v) := by
  obtain ⟨c,hc,b⟩ := hw.cap
  refine Pred.congr (P := fun x => ∃ i, m.O.le i (m.O.len (c x)) ∧
    ∃ j, m.O.le j (m.O.len (c x)) ∧ m.R.addFn i j = m.h.size (w x) ∧
      ∃ u v, w x = u ⋄ v ∧ m.h.size u = i ∧ F x u v) ?_ ?_
  · apply hc.sharpEx
    intro Δ r e i hi
    apply (hc.lift e).sharpEx
    intro Θ s f j hj
    apply (hw.lift (e.comp f)).atCut (F := fun x => F (r (s x))) (hi.lift f) hj
    intro U t g
    exact hf ((e.comp f).comp g)
  intro x
  constructor
  · rintro ⟨_,_,_,_,_,u,v,eq,_,h⟩
    exact ⟨u,v,eq,h⟩
  · rintro ⟨u,v,eq,h⟩
    have le := m.R.trans (size_bound (w x)) (m.h.len_mono (b x))
    rw [eq,size_cat] at le
    exact ⟨_,m.R.trans (m.R.le_add_right ..) le,_,m.R.trans (m.R.le_add_left ..) le,
      by rw [eq,size_cat],u,v,eq,rfl,h⟩

theorem eachCut (hw : WordDef m Γ w)
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u v : WFn m.h Δ},
      WordDef m Δ u → WordDef m Δ v → Pred m.O Δ (fun x => F (r x) (u x) (v x))) :
    Pred m.O Γ (fun x => ∀ u v, w x = u ⋄ v → F x u v) :=
  (hw.cut (F := fun x u v => ¬ F x u v)
    (fun {_ _} e {_ _} hu hv => (hf e hu hv).neg)).neg.congr (fun _ => by simp)

theorem subword (hw : WordDef m Γ w)
    {G : Γ.X → m.R.Word → m.R.Word → m.R.Word → Prop}
    (hg : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a v : WFn m.h Δ},
      WordDef m Δ u → WordDef m Δ a → WordDef m Δ v →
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

theorem factor (hp : WordDef m Γ w)
    {P : Γ.X → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn m.h Δ},
      WordDef m Δ a → Pred m.O Δ (fun x => P (r x) (a x))) :
    Pred m.O Γ (fun x => ∃ a, Occurs m.stream a (w x) ∧ P x a) := by
  refine (hp.subword (G := fun x _ a _ => P x a)
    (fun {_ _} e {_ _ _} _ ha _ => hf e ha)).congr ?_
  intro x
  constructor
  · rintro ⟨l,a,r,he,hf⟩
    exact ⟨a,⟨l,r,he.trans (m.stream.assoc _ _ _)⟩,hf⟩
  · rintro ⟨a,⟨l,r,he⟩,hf⟩
    exact ⟨l,a,r,he.trans (m.stream.assoc _ _ _).symm,hf⟩

end SIT.Sharp.WordDef
