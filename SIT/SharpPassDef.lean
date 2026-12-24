import SIT.SharpPassLaws
import SIT.SharpWellBounds

/-! # Uniform bounded formula for the nonrecursive guard-interval scan -/
namespace SIT.Sharp.Syntax
open Grammar Words Uniform MatrixScan
noncomputable section
variable {Γ : Ctx} {x w l a : WFn Γ} (T : Tallies) (L : Fm)

theorem starts_def (t : Tok) (hw : WNum Γ w) :
    Uniform.Pred Γ (fun m y => starts t (w m y)) := by
  refine (hw.cut (F := fun m _ u _ => u = m.R.word [t])
    (fun {_ _} _ {_ _} hu _ => hu.eq (.word _ _))).congr ?_
  intro m y
  exact ⟨fun ⟨_,v,h,rfl⟩ => ⟨v,h⟩,fun ⟨v,h⟩ => ⟨_,v,h,rfl⟩⟩

theorem binder_def (hw : WNum Γ w)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {x g : WFn Δ},
      WNum Δ x → WNum Δ g → Uniform.Pred Δ (fun m y => P m (r m y) (x m y) (g m y))) :
    Uniform.Pred Γ (fun m y => ∃ x g d, binder T L (w m y) x g d ∧ P m y x g) := by
  refine (hw.cut (F := fun m y u r => u = m.R.word [.all] ∧
    ∃ x z, r = x ⋄ z ∧ x.isName ∧ ∃ t v, z = t ⋄ v ∧ t = m.R.word [.imp] ∧
    ∃ g d, v = g ⋄ d ∧ T.form m g ∧ Guard L x g ∧ T.form m d ∧ P m y x g) ?_).congr ?_
  · intro Δ r e u v hu hv
    apply (hu.eq (.word _ _)).and
    apply hv.cut
    intro Θ s f x z hx hz
    apply hx.isName.and
    apply hz.cut
    intro Ξ t k i q hi hq
    apply (hi.eq (.word _ _)).and
    apply hq.cut
    intro Υ j g b d hb hd
    have xx := hx.lift (k.comp g)
    exact (T.form_def hb).and ((guard_def L xx hb).and
      ((T.form_def hd).and (hp (e.comp (f.comp (k.comp g))) xx hb)))
  intro m y
  constructor
  · rintro ⟨_,_,h,rfl,x,_,rfl,hx,_,_,rfl,rfl,g,d,rfl,hg,t,hd,p⟩
    exact ⟨x,g,d,⟨h,hx,hg,t,hd⟩,p⟩
  · rintro ⟨x,g,d,⟨h,hx,hg,t,hd⟩,p⟩
    exact ⟨_,_,h,rfl,x,_,rfl,hx,_,_,rfl,rfl,g,d,rfl,hg,t,hd,p⟩

theorem bad_def (hw : WNum Γ w) :
    Uniform.Pred Γ (fun m y => bad T L (w m y)) := by
  apply (starts_def .bd hw).or
  apply (starts_def .all hw).and
  apply Uniform.Pred.neg
  refine (binder_def T L hw (P := fun _ _ x _ => x = x)
    (fun {_ _} _ {_ _} hx _ => hx.eq hx)).congr ?_
  intro m y
  simp

theorem covers_def (hw : WNum Γ w) (hl : WNum Γ l) (ha : WNum Γ a) :
    Uniform.Pred Γ (fun m y => covers T L (w m y) (l m y) (a m y)) := by
  refine (hw.subword (G := fun m y p b _ => ∃ x g d, binder T L b x g d ∧
    ∃ u v, g = u ⋄ a m y ⋄ v ∧ l m y = p ⋄ header x ⋄ u) ?_).congr ?_
  · intro Δ r e p b q hp hb _
    apply binder_def T L hb
    intro Θ s f x g hx hg
    have zz := e.comp f
    refine (hg.subword (G := fun m y u a' _ => a' = a m (r m (s m y)) ∧
      l m (r m (s m y)) = p m (s m y) ⋄ header (x m y) ⋄ u) ?_).congr ?_
    · intro Ξ t i u v z hu hv _
      have h := (WNum.word Θ [.all]).cat (hx.cat (.word _ [.imp]))
      exact (hv.eq (ha.lift (zz.comp i))).and ((hl.lift (zz.comp i)).eq
        ((hp.lift (f.comp i)).cat ((h.lift i).cat hu)))
    intro m y
    constructor
    · rintro ⟨u,_,v,h,rfl,k⟩
      exact ⟨u,v,h.trans (assoc ..),k⟩
    · rintro ⟨u,v,h,k⟩
      exact ⟨u,_,v,h.trans (assoc ..).symm,rfl,k⟩
  intro m y
  simp only [covers,assoc]

theorem pass_def (hw : WNum Γ w) :
    Uniform.Pred Γ (fun m i => pass T L (w m i)) := by
  refine (hw.subword (G := fun m i l a _ => T.form m a ∧ bad T L a ∧
    ¬covers T L (w m i) l a) ?_).neg.congr ?_
  · intro Δ r e l a z hl ha _
    exact (T.form_def ha).and ((bad_def T L ha).and (covers_def T L (hw.lift e) hl ha).neg)
  intro m i
  simp [pass,assoc]

def matrix (m : World) (w : m.R.Word) :=
  T.form m w ∧ WellBounds w ∧ Absent w ∧ pass T L w

theorem matrix_def (hw : WNum Γ w) :
    Uniform.Pred Γ (fun m i => matrix T L m (w m i)) :=
  (T.form_def hw).and (hw.wellBounds.and (hw.absent.and (pass_def T L hw)))

end
end SIT.Sharp.Syntax
