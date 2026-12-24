import Bridge.Lookup

/-!
# Sharp evaluation of a fixed constructor layout

Input cuts use a counted source. Each child or name occurrence is read
once by the corresponding sharp word binder. No parsing assumption is
made about the assembled output word.
-/
namespace SIT.Sharp.Recast.Build
open FragDef FragLengthGraph Words Grammar
open FragNode (Layout)
noncomputable section
variable {m : World} {Γ Δ : Ctx m.D} {N T : Γ.X → Map m} {x : WFn m.h Γ}

def Binds (m : World) (Γ : Ctx m.D) (N : Γ.X → Map m) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn m.h Δ}, WordDef m Δ a →
    ∀ {G : Δ.X → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {s : Θ.X → Δ.X}, Ext Θ Δ s → ∀ {v : WFn m.h Θ},
        WordDef m Θ v → Pred m.O Θ (fun y => G (s y) (v y))) →
      Pred m.O Δ (fun y => ∃ v, N (r y) (a y) v ∧ G y v)

theorem Binds.lift (n : Binds m Γ N) {r : Δ.X → Γ.X} (h : Ext Δ Γ r) :
    Binds m Δ (fun y => N (r y)) :=
  fun {_ _} f {_} => n (h.comp f)

def OnWords (m : World) (Γ : Ctx m.D) (G : Γ.X → m.R.Word → Prop) :=
  ∀ {Θ : Ctx m.D} {s : Θ.X → Γ.X}, Ext Θ Γ s → ∀ {v : WFn m.h Θ},
    WordDef m Θ v → Pred m.O Θ (fun y => G (s y) (v y))

private theorem idE (Γ : Ctx m.D) : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩

theorem input_def (hN : Binds m Γ N) (hT : Binds m Γ T) (b : Bool) (hx : Counted m Γ x)
    {G : Γ.X → m.R.Word → Prop} (hG : OnWords m Γ G) :
    Pred m.O Γ (fun y => ∃ v, input (N y) (T y) b (x y) v ∧ G y v) := by
  cases b
  · refine (hx.toWordDef.isName.and (hN (idE Γ) hx.toWordDef (G := G) hG)).congr ?_
    intro y
    exact ⟨fun ⟨h,v,a,g⟩ => ⟨v,⟨h,a⟩,g⟩,fun ⟨v,⟨h,a⟩,g⟩ => ⟨h,v,a,g⟩⟩
  · refine (hx.form.and (hT (idE Γ) hx.toWordDef (G := G) hG)).congr ?_
    intro y
    exact ⟨fun ⟨h,v,a,g⟩ => ⟨v,⟨h,a⟩,g⟩,fun ⟨v,⟨h,a⟩,g⟩ => ⟨h,v,a,g⟩⟩

theorem parts_def (L : Layout) (hN : Binds m Γ N) (hT : Binds m Γ T) (d : Tok)
    (bs : List Bool) (hx : Counted m Γ x)
    {G : Γ.X → m.R.Word → Prop} (hG : OnWords m Γ G) :
    Pred m.O Γ (fun y => ∃ v, parts L (N y) (T y) d bs (x y) v ∧ G y v) := by
  induction bs generalizing Γ with
  | nil =>
    refine ((hx.toWordDef.eq (.empty m Γ)).and (hG (idE Γ) (.empty m Γ))).congr ?_
    intro y
    exact ⟨fun ⟨h,g⟩ => ⟨_,⟨h,rfl⟩,g⟩,fun ⟨_,⟨h,e⟩,g⟩ => ⟨h,e ▸ g⟩⟩
  | cons b bs ih =>
    let head := m.R.word (L.pre d bs.length)
    let rest := fun y a u => ∃ z, input (N y) (T y) b a z ∧
      ∃ v, parts L (N y) (T y) d bs u v ∧ G y (head ⋄ z ⋄ v)
    refine (hx.cut (F := rest) ?_).congr ?_
    · intro Δ r e a u ha hu
      apply input_def (N := fun y => N (r y)) (T := fun y => T (r y))
        (hN.lift e) (hT.lift e) b ha
        (G := fun y z => ∃ v, parts L (N (r y)) (T (r y)) d bs (u y) v ∧ G (r y) (head ⋄ z ⋄ v))
      intro Θ s f z hz
      let g := e.comp f
      apply ih (N := fun y => N (r (s y))) (T := fun y => T (r (s y)))
        (hN.lift g) (hT.lift g) (hu.lift f) (G := fun y v => G (r (s y)) (head ⋄ z y ⋄ v))
      intro Ξ t l v hv
      exact hG (g.comp l) ((WordDef.word m Ξ (L.pre d bs.length)).cat ((hz.lift l).cat hv))
    · intro y
      constructor
      · rintro ⟨a,u,e,z,h,v,r,g⟩
        exact ⟨_,⟨a,u,e,z,v,rfl,h,r⟩,g⟩
      · rintro ⟨w,⟨a,u,e,z,v,rfl,h,r⟩,g⟩
        exact ⟨a,u,e,z,h,v,r,g⟩

theorem node_def (L : Layout) (hN : Binds m Γ N) (hT : Binds m Γ T)
    (hx : Counted m Γ x) {G : Γ.X → m.R.Word → Prop} (hG : OnWords m Γ G) :
    Pred m.O Γ (fun y => ∃ v, node L (N y) (T y) (x y) v ∧ G y v) := by
  let rest := fun y d => ∃ u, x y = m.R.word [d] ⋄ u ∧
    ∃ v, parts L (N y) (T y) d (slots d) u v ∧ G y (m.R.word (L.header d) ⋄ v)
  refine (Counted.anyTag (m := m) formTags (P := rest) ?_).congr ?_
  · intro d
    refine (hx.cut (F := fun y a u => a = m.R.word [d] ∧
      ∃ v, parts L (N y) (T y) d (slots d) u v ∧ G y (m.R.word (L.header d) ⋄ v)) ?_).congr ?_
    · intro Δ r e a u ha hu
      apply (ha.toWordDef.eq (.word m Δ [d])).and
      apply parts_def L (N := fun y => N (r y)) (T := fun y => T (r y)) (hN.lift e)
        (hT.lift e) d (slots d) hu (G := fun y v => G (r y) (m.R.word (L.header d) ⋄ v))
      intro Θ s f v hv
      exact hG (e.comp f) ((WordDef.word m Θ (L.header d)).cat hv)
    · intro y
      exact ⟨fun ⟨_,u,h,rfl,g⟩ => ⟨u,h,g⟩,fun ⟨u,h,g⟩ => ⟨_,u,h,rfl,g⟩⟩
  · intro y
    constructor
    · rintro ⟨d,hd,u,e,v,p,g⟩
      exact ⟨_,⟨d,hd,u,v,e,rfl,p⟩,g⟩
    · rintro ⟨_,⟨d,hd,u,v,e,rfl,p⟩,g⟩
      exact ⟨d,hd,u,e,v,p,g⟩

theorem body_def (L : Layout) (hN : Binds m Γ N) (hT : Binds m Γ T)
    (hx : Counted m Γ x) {M : Γ.X → m.R.Word → Prop}
    (hM : Pred m.O Γ (fun y => M y (x y)))
    {G : Γ.X → m.R.Word → Prop} (hG : OnWords m Γ G) :
    Pred m.O Γ (fun y => ∃ v, body L (N y) (T y) (M y) (x y) v ∧ G y v) := by
  refine ((hM.and (node_def L hN hT hx hG)).or
    (hM.neg.and (hG (idE Γ) (.word m Γ (word L.fallback))))).congr ?_
  intro y
  constructor
  · rintro (⟨h,v,n,g⟩|⟨h,g⟩)
    · exact ⟨v,.inl ⟨h,n⟩,g⟩
    · exact ⟨_,.inr ⟨h,rfl⟩,g⟩
  · rintro ⟨v,⟨h,n⟩|⟨h,rfl⟩,g⟩
    · exact .inl ⟨h,v,n,g⟩
    · exact .inr ⟨h,g⟩

end
end SIT.Sharp.Recast.Build
