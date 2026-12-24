import SIT.SharpLocalField

/-! The local counting algorithm is total. The arbitrarily long loops are
justified by rank-zero induction; the depth of the tree is standard. -/
namespace SIT.Sharp.LocalCount
open Semantics FragBuss FragDef
variable {D : Type} {R : Ops D} {Γ : Ctx D} {σ : Val D} {x : Γ.X} {n : Nat}

theorem Stage.start (H : R.Models 0) (z r l a : D) (C : D → D → Prop) :
    Stage R z r l C a R.zero R.zero := by
  refine ⟨H.discrete.least _,R.zero,H.discrete.least _,?_,Or.inl ⟨rfl,rfl⟩⟩
  exact fun i _ hi => False.elim (hi (H.discrete.least i))

theorem Stage.step (H : R.Models 0) {z r a k c : D} {C : D → D → Prop}
    (g : Good H z r (n+1)) (hk : R.le (R.succ k) r)
    (hC : ∀ i, ∃ d, R.le d (width R r n) ∧ C i d)
    (h : Stage R z r (width R r n) C a k c) :
    ∃ t, R.le t (R.len z) ∧ Stage R z r (width R r n) C a (R.succ k) t := by
  let l := width R r n
  obtain ⟨hc,V,_,f,last⟩ := h
  obtain ⟨d,hd,cd⟩ := hC (R.add a (R.mul k l))
  have ht : R.le (R.add c d) (R.mul (R.succ k) l) := by
    rw [succ_mul H]
    exact add_mono H hc hd
  have wt : R.le (R.add c d) (width R r (n+1)) :=
    H.discrete.trans ht (H.discrete.mul_mono l hk)
  have tn := H.discrete.trans wt g.fits
  obtain ⟨W,hw,last',keep⟩ := Field.append H g hk
    (H.discrete.trans (H.len_mono wt) g.small) V
  refine ⟨_,tn,ht,W,hw,?_,last'⟩
  intro i hi hki
  have ik : R.le i k := (H.discrete.add_le _ _ R.one).mpr (H.discrete.discrete hki)
  by_cases h : R.le k i
  · have e := H.discrete.antisymm ik h
    subst i
    exact ⟨c,H.discrete.trans (lo H _ _) tn, keep k c ik last,
      d,H.discrete.trans hd g.down.fits,cd,last'⟩
  obtain ⟨u,hu,fi,v,hv,cv,fv⟩ := f i hi h
  exact ⟨u,hu,keep _ _ ik fi,v,hv,cv,keep _ _ (H.discrete.discrete h) fv⟩

variable {z b r : Fn Γ} {C : Γ.X → D → D → Prop} {P : Γ.X → D → Prop}

theorem Stage.exists_count (H : R.Models 0) (hz : Num R Γ z)
    (hr : Num R Γ r) (hC : Test2 R Γ C) (hs : Γ.sat σ x)
    (g : Good H (z x) (r x) (n+1))
    (total : ∀ i, ∃ d, R.le d (width R (r x) n) ∧ C x i d) (a : D) :
    ∃ c, Stage R (z x) (r x) (width R (r x) n) (C x) a (r x) c := by
  let F : Γ.push.X → D → Prop := fun y k => R.le k (r y.1) →
    ∃ c, R.le c (R.len (z y.1)) ∧ Stage R (z y.1) (r y.1) (width R (r y.1) n) (C y.1) y.2 k c
  have hf : Pred R Γ.push.push (fun y => F y.1 y.2) := by
    have e := Γ.ext.comp Γ.push.ext
    have hk := Num.last R Γ.push
    have ha := (Num.last R Γ).lift Γ.push.ext
    unfold F
    apply (hk.leS (hr.lift e)).imp
    apply (hz.lift e).sharpEx
    intro Δ s f v hv
    have e' := e.comp f
    exact Stage.defn (hz.lift e') (hr.lift e') ((width.num hr n).lift e')
      (hC.lift e') (ha.lift f) (hk.lift f) hv
  have start : F (x,a) R.zero :=
    fun _ => ⟨R.zero,H.discrete.least _,Stage.start H _ _ _ _ _⟩
  have step' (k) (h : F (x,a) k) : F (x,a) (R.succ k) := by
    intro hk
    obtain ⟨_,_,stage⟩ := h (H.discrete.trans (lo H _ R.one) hk)
    exact Stage.step H g hk total stage
  obtain ⟨c,_,hc⟩ := induct H (F:=F) (Ctx.assign hs a) hf start step' (r x)
    (H.discrete.refl _)
  exact ⟨c,hc⟩

theorem Tree.exists_count (H : R.Models 0) (hz : Num R Γ z)
    (hr : Num R Γ r) (hp : Test R Γ P) (hs : Γ.sat σ x)
    (g : Good H (z x) (r x) n) (a : D) :
    ∃ c, R.le c (width R (r x) n) ∧ Tree R (z x) (r x) (P x) n a c := by
  induction n generalizing a with
  | zero =>
    by_cases h : P x a
    · exact ⟨_,H.discrete.refl _,Or.inl ⟨h,rfl⟩⟩
    · exact ⟨_,H.discrete.least _,Or.inr ⟨h,rfl⟩⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := Stage.exists_count (C := fun y => Tree R (z y) (r y) (P y) n) H hz hr (Tree.defn hz hr hp n) hs g (ih g.down) a
    exact ⟨c,hc.1,hc⟩

theorem Count.exists_count (H : R.Models 0) (hz : Num R Γ z)
    (_hb : Num R Γ b) (hr : Num R Γ r) (hp : Test R Γ P) (hs : Γ.sat σ x)
    (g : Budget.Block H (R.len (z x)) (b x) (r x)) (a : D) :
    ∃ c, Count R (z x) (b x) (r x) (P x) a c := by
  by_cases h : b x = R.one
  · by_cases ha : P x a
    · exact ⟨_,g.pos,Or.inl ⟨h,Or.inl ⟨ha,rfl⟩⟩⟩
    · exact ⟨_,H.discrete.least _,Or.inl ⟨h,Or.inr ⟨ha,rfl⟩⟩⟩
  obtain ⟨w,g'⟩ := good_of_large H g h
  obtain ⟨c,hc,t⟩ := Tree.exists_count H hz hr hp hs g' a
  exact ⟨c,w.symm ▸ hc,Or.inr ⟨h,t⟩⟩

end SIT.Sharp.LocalCount
