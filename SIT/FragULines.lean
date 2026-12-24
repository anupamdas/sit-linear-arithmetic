import SIT.FragUWord
import SIT.FragCheckWindows
import SIT.RowStream

/-!
# Uniform bounded scans for actual proof segments

All the definitions below range over arbitrary model words. A single
functional formula works in every first-level model. Each scan uses
only the word itself as ambient storage bound.
-/
namespace SIT.FragU
open FragBuss FragTable FragCheck.Pattern

variable {Γ : Ctx} {p q a : WFn Γ}

theorem WNum.push (hp : WNum Γ p) (ha : WNum Γ a) :
    WNum Γ (fun m x => m.stream.push (p m x) (a m x)) :=
  (hp.cat ha).cat (WNum.sep Γ)

theorem WNum.pref (hp : WNum Γ p) (hq : WNum Γ q) :
    Pred Γ (fun m x => ∃ z, q m x = m.stream.cat (p m x) z) := by
  refine (hq.cut (F := fun m x u _ => p m x = u) ?_).congr ?_
  · intro Δ r e u v hu _
    exact (hp.lift e).eq hu
  · intro m x
    constructor
    · rintro ⟨_,z,h,rfl⟩
      exact ⟨z,h⟩
    · rintro ⟨z,h⟩
      exact ⟨_,z,h,rfl⟩

theorem WNum.breakAt (hp : WNum Γ p) :
    Pred Γ (fun m x => m.stream.breakAt (p m x)) := by
  apply (hp.eq (WNum.empty Γ)).or
  refine (hp.cut (F := fun m _ _ v => m.stream.sep = v) ?_).congr ?_
  · intro Δ r _ u v _ hv
    exact (WNum.sep Δ).eq hv
  · intro m x
    constructor
    · rintro ⟨u,_,h,rfl⟩
      exact ⟨u,h⟩
    · rintro ⟨u,h⟩
      exact ⟨u,_,h,rfl⟩

theorem WNum.clean (ha : WNum Γ a) :
    Pred Γ (fun m x => m.stream.clean (a m x)) := by
  apply Pred.neg
  refine (ha.subword (G := fun m _ _ y _ => m.stream.sep = y) ?_).congr ?_
  · intro Δ r _ u y v _ hy _
    exact (WNum.sep Δ).eq hy
  · intro m x
    constructor
    · rintro ⟨u,_,v,h,rfl⟩
      exact ⟨u,v,h⟩
    · rintro ⟨u,v,h⟩
      exact ⟨u,_,v,h,rfl⟩

theorem WNum.segment (hp : WNum Γ p) (hq : WNum Γ q) (ha : WNum Γ a) :
    Pred Γ (fun m x => m.stream.segment (p m x) (q m x) (a m x)) :=
  hq.breakAt.and (ha.clean.and ((hq.push ha).pref hp))

theorem WNum.member (hp : WNum Γ p) (ha : WNum Γ a) :
    Pred Γ (fun m x => m.stream.member (p m x) (a m x)) := by
  refine (hp.cut (F := fun m x q _ => m.stream.segment (p m x) q (a m x)) ?_).congr ?_
  · intro Δ r e q v hq _
    exact (hp.lift e).segment hq (ha.lift e)
  · intro m x
    constructor
    · rintro ⟨q,_,_,h⟩
      exact ⟨q,h⟩
    · rintro ⟨q,h⟩
      obtain ⟨v,hv⟩ := h.2.2
      rw [m.stream.assoc,m.stream.assoc] at hv
      exact ⟨q,_,hv,h⟩

theorem WNum.eachSegment (hp : WNum Γ p)
    {F : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {u a : WFn Δ},
      WNum Δ u → WNum Δ a → Pred Δ (fun m x => F m (r m x) (u m x) (a m x))) :
    Pred Γ (fun m x => ∀ u a, m.stream.segment (p m x) u a → F m x u a) := by
  refine (hp.subword (G := fun m x u a _ =>
    m.stream.segment (p m x) u a ∧ ¬F m x u a) ?_).neg.congr ?_
  · intro Δ r e u a v hu ha _
    exact ((hp.lift e).segment hu ha).and (hf e hu ha).neg
  · intro m x
    constructor
    · intro n u a g
      obtain ⟨v,hv⟩ := g.2.2
      rw [m.stream.assoc] at hv
      exact Classical.byContradiction (fun k => n ⟨u,a,_,hv,g,k⟩)
    · rintro h ⟨u,a,_,_,g,k⟩
      exact k (h u a g)

theorem WNum.factor (hp : WNum Γ p)
    {F : ∀ m, Γ.X m → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r → ∀ {a : WFn Δ},
      WNum Δ a → Pred Δ (fun m x => F m (r m x) (a m x))) :
    Pred Γ (fun m x => ∃ a, Occurs m.stream a (p m x) ∧ F m x a) := by
  refine (hp.subword (G := fun m x _ a _ => F m x a)
    (fun {_ _} e {_ _ _} _ ha _ => hf e ha)).congr ?_
  intro m x
  constructor
  · rintro ⟨l,a,r,he,hf⟩
    exact ⟨a,⟨l,r,he.trans (m.stream.assoc _ _ _)⟩,hf⟩
  · rintro ⟨a,⟨l,r,he⟩,hf⟩
    exact ⟨l,a,r,he.trans (m.stream.assoc _ _ _).symm,hf⟩

end SIT.FragU
