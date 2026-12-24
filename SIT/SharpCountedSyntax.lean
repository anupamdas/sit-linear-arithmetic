import SIT.SharpCountedForm
import SIT.SharpWordGuards

/-! # Sharp matrix recognition using fixed census parameters -/
namespace SIT.Sharp.Counted
open FragDef Grammar Words Syntax
variable {m : World} {Γ : Ctx m.D} {x w l a : WFn m.h Γ} (L : Fm)

theorem starts_def (t : Tok) (hw : Counted m Γ w) :
    Pred m.O Γ (fun y => starts t (w y)) := by
  refine (hw.cut (F := fun _ u _ => u = m.R.word [t])
    (fun {_ _} _ {_ _} hu _ => hu.toWordDef.eq (.word _ _ _))).congr ?_
  intro y
  exact ⟨fun ⟨_,v,h,rfl⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨_,v,h,rfl⟩⟩

theorem binder_def (hw : Counted m Γ w)
    {P : Γ.X → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {x g : WFn m.h Δ},
      Counted m Δ x → Counted m Δ g → Pred m.O Δ (fun y => P (r y) (x y) (g y))) :
    Pred m.O Γ (fun y => ∃ x g d, binder tallies L (w y) x g d ∧ P y x g) := by
  refine (hw.cut (F := fun y u r => u = m.R.word [.all] ∧
    ∃ x z, r = x ⋄ z ∧ x.isName ∧ ∃ t v, z = t ⋄ v ∧ t = m.R.word [.imp] ∧
    ∃ g d, v = g ⋄ d ∧ tallies.form m g ∧ Guard L x g ∧ tallies.form m d ∧ P y x g) ?_).congr ?_
  · intro Δ r e u v hu hv
    apply (hu.toWordDef.eq (.word _ _ _)).and
    apply hv.cut
    intro Θ s f x z hx hz
    apply hx.toWordDef.isName.and
    apply hz.cut
    intro Ξ t k i q hi hq
    apply (hi.toWordDef.eq (.word _ _ _)).and
    apply hq.cut
    intro Υ j g b d hb hd
    have xx := hx.lift (k.comp g)
    exact hb.form.and ((WordDef.guard L xx.toWordDef hb.toWordDef).and
      (hd.form.and (hp (e.comp (f.comp (k.comp g))) xx hb)))
  intro y
  constructor
  · rintro ⟨_,_,h,rfl,x,_,rfl,hx,_,_,rfl,rfl,g,d,rfl,hg,t,hd,p⟩
    exact ⟨x,g,d,⟨h,hx,hg,t,hd⟩,p⟩
  · rintro ⟨x,g,d,⟨h,hx,hg,t,hd⟩,p⟩
    exact ⟨_,_,h,rfl,x,_,rfl,hx,_,_,rfl,rfl,g,d,rfl,hg,t,hd,p⟩

theorem bad_def (hw : Counted m Γ w) :
    Pred m.O Γ (fun y => bad tallies L (w y)) := by
  apply (starts_def .bd hw).or
  apply (starts_def .all hw).and
  apply Pred.neg
  refine (binder_def L hw (P := fun _ x _ => x = x)
    (fun {_ _} _ {_ _} hx _ => hx.toWordDef.eq hx.toWordDef)).congr ?_
  intro y
  simp

theorem covers_def (hw : Counted m Γ w) (hl : Counted m Γ l) (ha : Counted m Γ a) :
    Pred m.O Γ (fun y => covers tallies L (w y) (l y) (a y)) := by
  refine (hw.subword (G := fun y p b _ => ∃ x g d, binder tallies L b x g d ∧
    ∃ u v, g = u ⋄ a y ⋄ v ∧ l y = p ⋄ header x ⋄ u) ?_).congr ?_
  · intro Δ r e p b q hp hb _
    apply binder_def L hb
    intro Θ s f x g hx hg
    have zz := e.comp f
    refine (hg.subword (G := fun y u a' _ => a' = a (r (s y)) ∧
      l (r (s y)) = p (s y) ⋄ header (x y) ⋄ u) ?_).congr ?_
    · intro Ξ t i u v z hu hv _
      have h := (WordDef.word m Θ [.all]).cat (hx.toWordDef.cat (.word _ _ [.imp]))
      exact (hv.toWordDef.eq (ha.toWordDef.lift (zz.comp i))).and ((hl.toWordDef.lift (zz.comp i)).eq
        ((hp.toWordDef.lift (f.comp i)).cat ((h.lift i).cat hu.toWordDef)))
    intro y
    constructor
    · rintro ⟨u,_,v,h,rfl,k⟩
      exact ⟨u,v,h.trans (assoc ..),k⟩
    · rintro ⟨u,v,h,k⟩
      exact ⟨u,_,v,h.trans (assoc ..).symm,rfl,k⟩
  intro y
  simp only [covers,assoc]

theorem pass_def (hw : Counted m Γ w) :
    Pred m.O Γ (fun i => Syntax.pass tallies L (w i)) := by
  refine (hw.subword (G := fun i l a _ => tallies.form m a ∧ bad tallies L a ∧
    ¬covers tallies L (w i) l a) ?_).neg.congr ?_
  · intro Δ r e l a z hl ha _
    exact ha.form.and ((bad_def L ha).and (covers_def L (hw.lift e) hl ha).neg)
  intro i
  simp [Syntax.pass,assoc]

theorem matrix (hw : Counted m Γ w) :
    Pred m.O Γ (fun i => Syntax.matrix tallies L m (w i)) :=
  hw.form.and (hw.toWordDef.wellBounds.and (hw.toWordDef.absent.and (pass_def L hw)))

end SIT.Sharp.Counted
