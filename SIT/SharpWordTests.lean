import SIT.SharpWordCuts

/-!
# Sharp tests on intervals, delimiters, lines, names and template slots

A word in any of the tests can itself be a factor, a concatenation of
fixed and variable pieces, or a parameter of arbitrary model length.
-/
namespace SIT.Sharp.WordDef
open Semantics FragBuss FragDef FragCheck.Pattern
variable {m : World} {Γ : Ctx m.D}
    {p q a : WFn m.h Γ}

theorem allPref (hp : WordDef m Γ p) {P : Γ.X → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      WordDef m Δ u → Pred m.O Δ (fun x => P (r x) (u x))) :
    Pred m.O Γ (fun x => ∀ u, Pref u (p x) → P x u) := by
  refine (hp.eachCut (F := fun x u _ => P x u)
    (by intro Δ r e u v hu _; exact hf e hu)).congr ?_
  intro x
  exact ⟨fun h u ⟨v,e⟩ => h u v e,fun h u v e => h u ⟨v,e⟩⟩

theorem push (hp : WordDef m Γ p) (ha : WordDef m Γ a) :
    WordDef m Γ (fun x => m.stream.push (p x) (a x)) :=
  (hp.cat ha).cat (sep m Γ)

theorem pref (hp : WordDef m Γ p) (hq : WordDef m Γ q) :
    Pred m.O Γ (fun x => ∃ z, q x = p x ⋄ z) := by
  refine (hq.cut (F := fun x u _ => p x = u) ?_).congr ?_
  · intro Δ r e u v hu _
    exact (hp.lift e).eq hu
  · intro x
    constructor
    · rintro ⟨_,z,h,rfl⟩
      exact ⟨z,h⟩
    · rintro ⟨z,h⟩
      exact ⟨_,z,h,rfl⟩

theorem breakAt (hp : WordDef m Γ p) :
    Pred m.O Γ (fun x => m.stream.breakAt (p x)) := by
  apply (hp.eq (empty m Γ)).or
  refine (hp.cut (F := fun _ _ v => m.stream.sep = v) ?_).congr ?_
  · intro Δ r _ u v _ hv
    exact (sep m Δ).eq hv
  · intro x
    constructor
    · rintro ⟨u,_,h,rfl⟩
      exact ⟨u,h⟩
    · rintro ⟨u,h⟩
      exact ⟨u,_,h,rfl⟩

theorem clean (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => m.stream.clean (a x)) := by
  apply Pred.neg
  refine (ha.subword (G := fun _ _ y _ => m.stream.sep = y) ?_).congr ?_
  · intro Δ r _ u y v _ hy _
    exact (sep m Δ).eq hy
  · intro x
    constructor
    · rintro ⟨u,_,v,h,rfl⟩
      exact ⟨u,v,h⟩
    · rintro ⟨u,v,h⟩
      exact ⟨u,_,v,h,rfl⟩

theorem segment (hp : WordDef m Γ p) (hq : WordDef m Γ q) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => m.stream.segment (p x) (q x) (a x)) :=
  hq.breakAt.and (ha.clean.and ((hq.push ha).pref hp))

theorem member (hp : WordDef m Γ p) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => m.stream.member (p x) (a x)) := by
  refine (hp.cut (F := fun x q _ => m.stream.segment (p x) q (a x)) ?_).congr ?_
  · intro Δ r e q v hq _
    exact (hp.lift e).segment hq (ha.lift e)
  · intro x
    constructor
    · rintro ⟨q,_,_,h⟩
      exact ⟨q,h⟩
    · rintro ⟨q,h⟩
      obtain ⟨v,hv⟩ := h.2.2
      rw [m.stream.assoc,m.stream.assoc] at hv
      exact ⟨q,_,hv,h⟩

theorem eachSegment (hp : WordDef m Γ p)
    {F : Γ.X → m.R.Word → m.R.Word → Prop}
    (hf : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u a : WFn m.h Δ},
      WordDef m Δ u → WordDef m Δ a → Pred m.O Δ (fun x => F (r x) (u x) (a x))) :
    Pred m.O Γ (fun x => ∀ u a, m.stream.segment (p x) u a → F x u a) := by
  refine (hp.subword (G := fun x u a _ =>
    m.stream.segment (p x) u a ∧ ¬F x u a) ?_).neg.congr ?_
  · intro Δ r e u a v hu ha _
    exact ((hp.lift e).segment hu ha).and (hf e hu ha).neg
  · intro x
    constructor
    · intro n u a g
      obtain ⟨v,hv⟩ := g.2.2
      rw [m.stream.assoc] at hv
      exact Classical.byContradiction (fun k => n ⟨u,a,_,hv,g,k⟩)
    · rintro h ⟨u,a,_,_,g,k⟩
      exact k (h u a g)

theorem ticks (hp : WordDef m Γ p) : WordDef m Γ (fun x => m.R.ticks (p x)) := by
  obtain ⟨c,hc,b⟩ := hp.cap
  refine ⟨hp.size.congr (fun _ => (size_eq ..).mpr rfl),⟨_,hc,?_⟩,?_⟩
  · intro x
    exact m.R.trans (m.R.add_le_add (m.R.least _) (m.R.refl _)) (b x)
  intro Δ r e i hi
  exact Bit.definable (Num.emb m.h Δ 0) hi

theorem rawZero (hp : WordDef m Γ p) :
    Pred m.O Γ (fun x => (p x).raw = m.R.emb 0) :=
  (hp.eq hp.ticks).congr fun _ =>
    ⟨fun h => congrArg RingOps.Word.raw h,fun h => RingOps.Word.ext rfl h⟩

theorem longVar (hp : WordDef m Γ p) :
    WordDef m Γ (fun x => FragWord.longVar m.R m.ind (p x)) :=
  hp.ticks.cat (word m Γ [.v])

theorem isName (hp : WordDef m Γ p) :
    Pred m.O Γ (fun x => (p x).isName) := by
  refine (hp.cut (F := fun _ u v => u.raw = m.R.emb 0 ∧ v = m.R.word [.v]) ?_).congr ?_
  · intro Δ r _ u v hu hv
    exact hu.rawZero.and (hv.eq (word m Δ [.v]))
  intro x
  rw [FragWord.Word.name_iff m.ind]
  constructor
  · rintro ⟨u,v,h,g,rfl⟩
    have t : u = m.R.ticks u := RingOps.Word.ext rfl g
    exact ⟨u,h.trans (congrArg (fun z => z ⋄ m.R.word [.v]) t)⟩
  · rintro ⟨u,h⟩
    exact ⟨m.R.ticks u,_,h,rfl,rfl⟩

end SIT.Sharp.WordDef
