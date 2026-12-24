import SIT.SharpReader

/-! # Compressed counting for arbitrary sharp tests in level-zero models -/
namespace SIT.Sharp
open FragBuss Semantics FragDef Blocks
variable {D : Type} {R : Ops D} {Γ : Ctx D} {x : Γ.X} {σ : Val D}
  {P : Γ.X → D → Prop} {z : Fn Γ}

theorem compressedCount (H : R.Models 0)
    (hx : Γ.sat σ x) (hz : Num R Γ z) (hp : TestDef R Γ P)
    {m : D} (small : R.le m (R.len (z x))) (nz : R.len (z x) ≠ R.zero) :
    ∃ b, R.le b (R.len (z x)) ∧ ∃ r, R.le r (R.len (z x)) ∧
    ∃ t, R.le t (R.len (z x)) ∧ ∃ w, R.le w (limit H (z x)) ∧
      PrefixLaw R m (P x) (Reader R (z x) b r t w (P x)) := by
  obtain ⟨b,r,g⟩ := Budget.exists_block H _ nz
  obtain ⟨t,lo,hi⟩ := div_exists H g.pos small
  have tt := H.discrete.trans lo small
  have hr : R.le r (R.len (z x)) := by
    rcases g.shape with ⟨_,e,_⟩ | ⟨_,e,d,_⟩
    · rw [e]; exact H.discrete.one_le nz
    · simp only [Budget.fourth,Budget.sq,Ops.Models.mul_eq] at d e
      have rp : R.le R.one r := by
        apply H.discrete.one_le
        intro eq
        have v := g.pos
        rw [e,eq,H.discrete.mul_zero,H.discrete.mul_zero] at v
        exact H.discrete.one_ne_zero (H.discrete.antisymm v (H.discrete.least _))
      have h := mul_l H r rp
      rw [H.discrete.mul_one] at h
      exact H.discrete.trans h (H.discrete.trans
        ((H.discrete.total _ _).resolve_right d) (len_le H _))
  let e := (Γ.ext.comp Γ.push.ext).comp Γ.push.push.ext
  have hz' := hz.lift e
  have hb := (Num.last R Γ).lift (Γ.push.ext.comp Γ.push.push.ext)
  have hr' := (Num.last R Γ.push).lift Γ.push.push.ext
  have ht := Num.last R Γ.push.push
  have hp' : TestDef R Γ.push.push.push (fun y => P y.1.1.1) :=
    fun {_ _} f {_} => hp (e.comp f)
  have hx' := Ctx.assign (Ctx.assign (Ctx.assign hx b) r) t
  have L := Part.law (P := fun y : Γ.push.push.push.X => P y.1.1.1) H hz' hb hr' hp' hx' g
  obtain ⟨w,hw,W⟩ := Blocks.build (F := fun y : Γ.push.push.push.X => Part R (z y.1.1.1) y.1.1.2 y.1.2 (P y.1.1.1)) H hx' hz' hb ht (Part.defn (P := fun y : Γ.push.push.push.X => P y.1.1.1) hz' hb hr' hp') g tt L
  exact ⟨b,g.fits,r,hr,t,div_bound H g.pos tt,w,hw,Blocks.law H L W g.pos g.fits small hi⟩

end SIT.Sharp
