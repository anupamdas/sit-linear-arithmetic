import SIT.FragPos

/-!
# Sharp scans over ordinary proof lines

A segment consists of two adjacent factors, followed by a separator and
an arbitrary suffix. All such factors are obtained by nested sharp scans.
The last line need not be standard and no list of positions is stored.
-/
namespace SIT.FragDef
open FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {p q a b t : WFn H Γ} {F : Γ.X → H.ring.Word → H.ring.Word → Prop}

local notation "St" h => FragWord.stream H.ring (H.ind.weak h)

theorem WNum.push (hp : WNum H Γ p) (ha : WNum H Γ a) (hi : 1 ≤ i) :
    WNum H Γ (fun x => (St hi).push (p x) (a x)) :=
  (hp.cat ha hi).cat (WNum.sep H Γ) hi

theorem WNum.pref (hp : WNum H Γ p) (hq : WNum H Γ q) (hi : 1 ≤ i) :
    Both R Γ (fun x => ∃ z, q x = (St hi).cat (p x) z) := by
  refine (hq.cut hi (F := fun x u _ => p x = u) ?_).congr ?_
  · intro Δ r e u v hu _
    exact (hp.lift e).eq hu
  · intro x
    constructor
    · rintro ⟨_,z,h,rfl⟩
      exact ⟨z,h⟩
    · rintro ⟨z,h⟩
      exact ⟨_,z,h,rfl⟩

theorem WNum.breakAt (hp : WNum H Γ p) (hi : 1 ≤ i) :
    Both R Γ (fun x => (St hi).breakAt (p x)) := by
  apply (hp.eq (WNum.empty H Γ)).or
  refine (hp.cut hi (F := fun _ _ v => (St hi).sep = v) ?_).congr ?_
  · intro Δ r _ u v _ hv
    exact (WNum.sep H Δ).eq hv
  · intro x
    constructor
    · rintro ⟨u,_,h,rfl⟩
      exact ⟨u,h⟩
    · rintro ⟨u,h⟩
      exact ⟨u,_,h,rfl⟩

theorem WNum.clean (ha : WNum H Γ a) (hi : 1 ≤ i) :
    Both R Γ (fun x => (St hi).clean (a x)) := by
  apply Both.neg
  refine (ha.subword hi (G := fun _ _ y _ => (St hi).sep = y) ?_).congr ?_
  · intro Δ r _ u y v _ hy _
    exact (WNum.sep H Δ).eq hy
  · intro x
    constructor
    · rintro ⟨u,_,v,h,rfl⟩
      exact ⟨u,v,h⟩
    · rintro ⟨u,v,h⟩
      exact ⟨u,_,v,h,rfl⟩

theorem WNum.segment (hp : WNum H Γ p) (hq : WNum H Γ q) (ha : WNum H Γ a) (hi : 1 ≤ i) :
    Both R Γ (fun x => (St hi).segment (p x) (q x) (a x)) :=
  (hq.breakAt hi).and ((ha.clean hi).and ((hq.push ha hi).pref hp hi))

theorem WNum.member (hp : WNum H Γ p) (ha : WNum H Γ a) (hi : 1 ≤ i) :
    Both R Γ (fun x => (St hi).member (p x) (a x)) := by
  refine (hp.cut hi (F := fun x q _ => (St hi).segment (p x) q (a x)) ?_).congr ?_
  · intro Δ r e q v hq _
    exact (hp.lift e).segment hq (ha.lift e) hi
  · intro x
    constructor
    · rintro ⟨q,_,_,h⟩
      exact ⟨q,h⟩
    · rintro ⟨q,h⟩
      obtain ⟨v,hv⟩ := h.2.2
      rw [(St hi).assoc,(St hi).assoc] at hv
      exact ⟨q,_,hv,h⟩

/-- Existentially defined properties of subwords can be checked at every
occurrence using sharply bounded universal quantifiers. -/
theorem WNum.allSubword (hp : WNum H Γ p) (hi : 1 ≤ i)
    {G : Γ.X → H.ring.Word → H.ring.Word → H.ring.Word → Prop}
    (hg : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a v : WFn H Δ},
      WNum H Δ u → WNum H Δ a → WNum H Δ v → Sig R Δ (fun x => G (r x) (u x) (a x) (v x))) :
    Sig R Γ (fun x => ∀ u a v, p x = (St hi).cat ((St hi).cat u a) v → G x u a v) := by
  refine (hp.allCut hi (F := fun x b v => ∀ u a, b = (St hi).cat u a → G x u a v) ?_).congr ?_
  · intro Δ r e b v hb hv
    apply hb.allCut hi (F := fun x u a => G (r x) u a (v x))
    intro Θ s d u a hu ha
    exact hg (e.comp d) hu ha (hv.lift d)
  · intro x
    constructor
    · intro h u a v e
      exact h _ v e u a rfl
    · rintro h _ v e u a rfl
      exact h u a v e

theorem WNum.allSegment (hp : WNum H Γ p) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a : WFn H Δ},
      WNum H Δ u → WNum H Δ a → Sig R Δ (fun x => F (r x) (u x) (a x))) :
    Sig R Γ (fun x => ∀ u a, (St hi).segment (p x) u a → F x u a) := by
  refine (hp.allSubword hi (G := fun x u a _ =>
    ¬(St hi).segment (p x) u a ∨ F x u a) ?_).congr ?_
  · intro Δ r e u a v hu ha _
    exact ((hp.lift e).segment hu ha hi).no.or (hf e hu ha)
  · intro x
    constructor
    · intro h u a g
      obtain ⟨v,hv⟩ := g.2.2
      rw [(St hi).assoc] at hv
      exact (h u a _ hv).resolve_left (fun n => n g)
    · intro h u a _ _
      exact Classical.or_iff_not_imp_left.mpr (fun g => h u a (Classical.byContradiction g))

theorem WNum.eachSegment (hp : WNum H Γ p) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a : WFn H Δ},
      WNum H Δ u → WNum H Δ a → Both R Δ (fun x => F (r x) (u x) (a x))) :
    Both R Γ (fun x => ∀ u a, (St hi).segment (p x) u a → F x u a) := by
  refine (hp.subword hi (G := fun x u a _ =>
    (St hi).segment (p x) u a ∧ ¬F x u a) ?_).neg.congr ?_
  · intro Δ r e u a v hu ha _
    exact ((hp.lift e).segment hu ha hi).and (hf e hu ha).neg
  · intro x
    constructor
    · intro n u a g
      obtain ⟨v,hv⟩ := g.2.2
      rw [(St hi).assoc] at hv
      exact Classical.byContradiction (fun k => n ⟨u,a,_,hv,g,k⟩)
    · rintro h ⟨u,a,_,_,g,k⟩
      exact k (h u a g)

end SIT.FragDef
