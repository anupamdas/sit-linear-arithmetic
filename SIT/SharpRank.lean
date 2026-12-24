import SIT.SharpCount

/-!
# Ranking the retained cells of a padded tape

Only the graph of the already constructed count table is used by
induction. A rank is the number of retained cells strictly before
the given input position.
-/
namespace SIT.Sharp
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ : Ctx D} {x : Γ.X} {σ : Val D}
    {n z : Fn Γ} {P : D → Prop} {C : Γ.X → D → D → Prop}

structure Ranked (R : Ops D) (n : D) (P : D → Prop) (A : D → D → Prop)
    : Prop extends PrefixLaw R n P A where
  mono : ∀ {i j c d}, R.le i j → R.le j n → A i c → A j d → R.le c d
  inverse : ∀ {s t}, A n t → ¬ R.le t s → ∃ i, ¬ R.le n i ∧ P i ∧ A i s
  span : ∀ {i s l}, A i s → R.le (R.add i l) n →
    (∀ k, ¬ R.le l k → P (R.add i k)) →
    ∀ k, R.le k l → A (R.add i k) (R.add s k)

variable (H : R.Models 0)
include H

theorem PrefixLaw.ranked (hx : Γ.sat σ x) (hz : Num R Γ z) (hn : Num R Γ n)
    (hc : RuleDef R Γ C) (small : R.le (n x) (R.len (z x)))
    (law : PrefixLaw R (n x) P (C x)) : Ranked R (n x) P (C x) := by
  let h := H.discrete
  refine ⟨law,?_,?_,?_⟩
  · intro i j c d ij jn ic jd
    let Q : Γ.push.push.X → D → Prop := fun y k => R.le k (n y.1.1) → R.le y.1.2 k →
      ∀ v, R.le v (R.len (z y.1.1)) → C y.1.1 k v → R.le y.2 v
    have defQ : Pred R Γ.push.push.push (fun y => Q y.1 y.2) := by
      let g := Γ.ext.comp (Γ.push.ext.comp Γ.push.push.ext)
      have hi := (Num.last R Γ).lift (Γ.push.ext.comp Γ.push.push.ext)
      have cv := (Num.last R Γ.push).lift Γ.push.push.ext
      have hk := Num.last R Γ.push.push
      unfold Q
      apply (hk.leS (hn.lift g)).imp
      apply (hi.leS hk).imp
      apply (hz.lift g).sharpAll
      intro Δ s f v hv
      exact (hc (g.comp f) (hk.lift f) hv).imp ((cv.lift f).leS hv)
    have st : Q ((x,i),c) R.zero := by
      intro zn iz u _ zu
      change R.le i _ at iz
      have eq := h.antisymm iz (h.least _)
      subst i
      exact law.unique zn ic zu ▸ h.refl c
    have step (k : D) (ih : Q ((x,i),c) k) : Q ((x,i),c) (R.succ k) := by
      intro le lo v _ kv
      change R.le i _ at lo
      change R.le c _
      by_cases ki : R.le i k
      · have lt := succ_not_le H le
        have b := (h.total _ _).resolve_right lt
        obtain ⟨u,ku⟩ := law.total k b
        have cu := ih b ki _ (h.trans (law.bound b ku) (h.trans b small)) ku
        rcases law.step lt ku kv with ⟨_,rfl⟩|⟨_,rfl⟩
        · exact h.trans cu (le_add H _ _)
        · exact cu
      · have eq := h.antisymm lo (h.discrete ki)
        subst i
        exact law.unique le ic kv ▸ h.refl c
    exact Sharp.induct H (F := Q) (Ctx.assign (Ctx.assign hx i) c) defQ st step
      j jn ij d (h.trans (law.bound jn jd) (h.trans jn small)) jd
  · intro s t nt st
    let Q : Γ.push.X → D → Prop := fun y k => ∃ v, R.le v (R.len (z y.1)) ∧
      C y.1 k v ∧ ¬ R.le v y.2
    have defQ : Pred R Γ.push.push (fun y => Q y.1 y.2) := by
      let g := Γ.ext.comp Γ.push.ext
      have hs := (Num.last R Γ).lift Γ.push.ext
      have hk := Num.last R Γ.push
      unfold Q
      apply (hz.lift g).sharpEx
      intro Δ u e v hv
      exact (hc (g.comp e) (hk.lift e) hv).and (hv.leS (hs.lift e)).neg
    have top : Q (x,s) (n x) := ⟨t,h.trans (law.bound (h.refl _) nt) small,nt,st⟩
    obtain ⟨k,l,⟨v,_,kv,sv⟩,first⟩ :=
      Sharp.least H (F := Q) (Ctx.assign hx s) defQ small top
    have ne : k ≠ R.zero := by
      rintro rfl
      have eq := law.unique l kv law.zero
      exact sv (eq ▸ h.least s)
    obtain ⟨i,rfl⟩ := h.predecessor ne
    have lt := succ_not_le H l
    have b := (h.total _ _).resolve_right lt
    obtain ⟨u,iu⟩ := law.total i b
    have us : R.le u s := Classical.byContradiction fun bad =>
      first i (h.succ_gt i) ⟨u,h.trans (law.bound b iu) (h.trans b small),iu,bad⟩
    rcases law.step lt iu kv with ⟨p,rfl⟩|⟨_,rfl⟩
    · have eq := h.antisymm us (le_not_succ H sv)
      exact ⟨i,lt,p,eq ▸ iu⟩
    · exact absurd us sv
  · intro i s l is last all
    let Q : Γ.push.push.push.X → D → Prop := fun y k => R.le k y.2 →
      C y.1.1.1 (R.add y.1.1.2 k) (R.add y.1.2 k)
    have defQ : Pred R Γ.push.push.push.push (fun y => Q y.1 y.2) := by
      let g := Γ.push.push.ext.comp Γ.push.push.push.ext
      let f := Γ.push.ext.comp g
      have hi := (Num.last R Γ).lift f
      have hs := (Num.last R Γ.push).lift g
      have hl := (Num.last R Γ.push.push).lift Γ.push.push.push.ext
      have hk := Num.last R Γ.push.push.push
      exact (hk.leS hl).imp (hc (Γ.ext.comp f) (hi.add hk) (hs.add hk))
    have start : Q (((x,i),s),l) R.zero := by
      intro _
      change C x (R.add i R.zero) (R.add s R.zero)
      rwa [h.add_zero,h.add_zero]
    have step (k : D) (ih : Q (((x,i),s),l) k) : Q (((x,i),s),l) (R.succ k) := by
      intro le
      change R.le _ l at le
      have lt := succ_not_le H le
      have prev := ih ((h.total _ _).resolve_right lt)
      have bound : R.le (R.succ (R.add i k)) (n x) := by
        rw [Functional.Ops.succ,h.add_assoc]
        exact h.trans (add_l H i le) last
      obtain ⟨u,nu⟩ := law.total _ bound
      have inc := (law.step (succ_not_le H bound) prev nu).resolve_right
        (fun no => no.1 (all k lt))
      change C x (R.add i (R.succ k)) (R.add s (R.succ k))
      rw [inc.2] at nu
      unfold Functional.Ops.succ at nu ⊢
      rwa [h.add_assoc,h.add_assoc] at nu
    exact Sharp.induct H (F := Q) (Ctx.assign (Ctx.assign (Ctx.assign hx i) s) l) defQ start step

namespace Ranked
variable {m i j c d : D} {A : D → D → Prop}

theorem below (h : Ranked R m P A) (ij : ¬ R.le j i) (jm : R.le j m)
    (p : P i) (ic : A i c) (jd : A j d) : ¬ R.le d c := by
  have step := H.discrete.discrete ij
  have sm := H.discrete.trans step jm
  obtain ⟨u,hu⟩ := h.total _ sm
  have inc := (h.step (succ_not_le H sm) ic hu).resolve_right (fun no => no.1 p)
  exact succ_not_le H (inc.2 ▸ h.mono step jm hu jd)

theorem same (h : Ranked R m P A) (li : ¬ R.le m i) (lj : ¬ R.le m j)
    (pi : P i) (pj : P j) (ic : A i c) (jc : A j c) : i = j := by
  let g := H.discrete
  exact g.antisymm
    (Classical.byContradiction fun jlt =>
      h.below H jlt ((g.total _ _).resolve_right li) pj jc ic (g.refl _))
    (Classical.byContradiction fun ilt =>
      h.below H ilt ((g.total _ _).resolve_right lj) pi ic jc (g.refl _))

end Ranked
end SIT.Sharp
