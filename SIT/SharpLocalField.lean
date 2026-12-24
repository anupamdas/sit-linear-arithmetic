import SIT.SharpLocalDef
import SIT.SharpRec

/-! Growing a table by one field, preserving all earlier field reads. -/
namespace SIT.Sharp.LocalCount
open Semantics FragBuss FragDef
variable {D : Type} {R : Ops D} {z r i j k a b c d l V : D} {n : Nat} {H : R.Models 0}

theorem succ_mul (H : R.Models 0) (i l : D) :
    R.mul (R.succ i) l = R.add (R.mul i l) l := by
  rw [Functional.Ops.succ,H.discrete.mul_comm,H.discrete.mul_add,
    H.discrete.mul_one,H.discrete.mul_comm]

theorem left_add_le (H : R.Models 0) (a b c : D) :
    R.le b c ↔ R.le (R.add a b) (R.add a c) := by
  rw [H.discrete.add_comm a b,H.discrete.add_comm a c]
  exact H.discrete.add_le _ _ _

theorem add_mono (H : R.Models 0) (h : R.le i j) (g : R.le a b) :
    R.le (R.add i a) (R.add j b) :=
  H.discrete.trans ((H.discrete.add_le _ _ _).mp h) ((left_add_le H _ _ _).mp g)

theorem lo (H : R.Models 0) (a b : D) : R.le a (R.add a b) :=
  (H.discrete.le_iff _ _).mpr ⟨b,rfl⟩

structure Good (H : R.Models 0) (z r : D) (n : Nat) : Prop where
  pos : R.le R.one r
  rn : R.le r (R.len z)
  hs : ¬R.le (R.len (R.len z)) (R.mul r r)
  fits : R.le (width R r n) (R.len z)
  small : R.le (R.len (width R r n)) r

theorem Good.down (g : Good H z r (n+1)) : Good H z r n := by
  have h : R.le (width R r n) (width R r (n+1)) := by
    have u := H.discrete.mul_mono (width R r n) g.pos
    rwa [H.discrete.mul_comm R.one,H.discrete.mul_one] at u
  exact ⟨g.pos,g.rn,g.hs,H.discrete.trans h g.fits,H.discrete.trans (H.len_mono h) g.small⟩

theorem good_of_large (H : R.Models 0) (g : Budget.Block H (R.len z) b r)
    (h : b ≠ R.one) : b = width R r 4 ∧ Good H z r 4 := by
  obtain ⟨_,eq,hs,small⟩ := g.shape.resolve_left (fun t => h t.1)
  simp only [Budget.fourth,Budget.sq,Ops.Models.mul_eq] at eq hs
  have w : b = width R r 4 := by
    simp only [eq,width,H.discrete.mul_one,H.discrete.mul_assoc]
  have rp : R.le R.one r := by
    apply H.discrete.one_le
    intro hr
    have hz := g.pos
    simp only [eq,hr,H.discrete.mul_zero] at hz
    exact H.discrete.one_ne_zero (H.discrete.antisymm hz (H.discrete.least _))
  have rn := H.discrete.mul_mono r rp
  rw [H.discrete.mul_comm R.one,H.discrete.mul_one] at rn
  have N := H.discrete.trans ((H.discrete.total _ _).resolve_right hs) (len_le H _)
  exact ⟨w,rp,H.discrete.trans rn N,hs,w ▸ g.fits,w ▸ small⟩

theorem Field.zero (H : R.Models 0) (h : Field R z r V R.zero c) : c = R.zero :=
  (h.resolve_right (fun ⟨i,_,e,_⟩ => H.discrete.succ_ne_zero i e)).2

theorem Field.unique (H : R.Models 0) (rn : R.le r (R.len z))
    (h : Field R z r V k c) (g : Field R z r V k d) : c = d := by
  rcases h with ⟨rfl,h⟩ | ⟨i,_,rfl,hc,f⟩
  · exact h.trans (g.zero H).symm
  obtain ⟨j,_,e,hd,t⟩ := g.resolve_left (fun v => H.discrete.succ_ne_zero _ v.1)
  have u : j = i := H.discrete.add_cancel e
  subst j
  apply bit_ext H hc hd
  intro j hj
  have hj' := H.discrete.trans ((H.discrete.total _ _).resolve_right hj) rn
  exact (f j hj' hj).trans (t j hj' hj).symm

private def write (R : Ops D) (z V c start i : D) : Prop :=
  (¬ R.le start i ∧ Bit R V i) ∨
    ∃ t, R.le t (R.len z) ∧ R.add start t=i ∧ Bit R c t

private theorem write_defn : Def5 R (write R) := by
  intro Γ z V c s i hz hv hc hs hi
  unfold write
  apply ((hs.leS hi).neg.and (Bit.definable hv hi)).or
  apply hz.sharpEx
  intro Δ t e j hj
  exact (((hs.lift e).add hj).eqS (hi.lift e)).and (Bit.definable (hc.lift e) hj)

private theorem within (H : R.Models 0) (h : R.le (R.succ i) k) (hj : ¬R.le r j) :
    ¬R.le (R.mul k r) (R.add (R.mul i r) j) := by
  have p := H.discrete.mul_mono r h
  rw [succ_mul H] at p
  exact fun bad => hj ((left_add_le H _ _ _).mpr (H.discrete.trans p bad))

theorem Field.append (H : R.Models 0) (g : Good H z r n)
    (hk : R.le (R.succ k) r) (hc : R.le (R.len c) r) (V : D) :
    ∃ W, R.le W (R.len z) ∧ Field R z r W (R.succ k) c ∧
      ∀ i u, R.le i k → Field R z r V i u → Field R z r W i u := by
  have len := H.discrete.trans (H.discrete.mul_mono r hk)
    (H.discrete.trans ((H.discrete.total _ _).resolve_right g.hs) (len_le H _))
  obtain ⟨W,hW,e⟩ := bitComp4 H (F := write R) write_defn z V c (R.mul k r) len
  have small := Budget.field_small H hk hW g.hs
  have kn := H.discrete.trans (lo H k R.one) (H.discrete.trans hk g.rn)
  refine ⟨W,(H.discrete.total _ _).resolve_right small,Or.inr ⟨k,kn,rfl,hc,?_⟩,?_⟩
  · intro j hj hj'
    rw [e _ (within H (H.discrete.refl _) hj')]
    refine ⟨fun h => Or.inr ⟨j,hj,rfl,h⟩,?_⟩
    rintro (⟨bad,_⟩|⟨t,_,et,ht⟩)
    · exact False.elim (bad (lo H _ _))
    · rw [H.discrete.add_comm _ t,H.discrete.add_comm _ j] at et
      exact (H.discrete.add_cancel et : t=j) ▸ ht
  · intro i u hi hu
    rcases hu with hu | ⟨s,hs,rfl,hc',f⟩
    · exact Or.inl hu
    refine Or.inr ⟨s,hs,rfl,hc',?_⟩
    intro j hj hj'
    have p := within H hi hj'
    have p' := within H (H.discrete.trans hi (lo H _ R.one)) hj'
    rw [e _ p',f j hj hj']
    refine ⟨fun t => Or.inl ⟨p,t⟩,?_⟩
    rintro (⟨_,t⟩|⟨v,_,et,_⟩)
    · exact t
    · exact False.elim (p ((H.discrete.le_iff _ _).mpr ⟨v,et⟩))

end SIT.Sharp.LocalCount
