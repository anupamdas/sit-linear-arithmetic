import Bridge.Coupled

/-!
# The two chronological replay obligations as sharp predicates

A lookup need only work on printed lines of the input. A lifted word
can be assembled as an expression from intervals of other fixed tapes.
We test its membership and that of the cached implication by sharp
word comparisons.
-/
namespace SIT.Sharp.Recast.Chronological
open FragDef Semantics
variable {m : World} {Γ Δ : Ctx m.D} {g : Δ.X → Γ.X}
noncomputable section

abbrev arrow (a b : m.R.Word) := m.R.word [.imp] ⋄ a ⋄ b
abbrev Map (m : World) := m.R.Word → m.R.Word

def Covers (f : Map m) (p r q : m.R.Word) :=
  (∀ a, m.stream.member p a → m.stream.member r a → m.stream.member q (f a)) ∧
  (∀ a, m.stream.member p a → ∀ b, m.stream.member p b →
    m.stream.member r (arrow a b) → m.stream.member q (arrow (f a) (f b)))

/-- The sharp lookup interface. The output of the lookup is passed
to a test rather than quantified as an arithmetic code. -/
def Reads (m : World) (Γ : Ctx m.D) (p : WFn m.h Γ) (f : Γ.X → Map m) : Prop :=
  ∀ {Δ : Ctx m.D} {g : Δ.X → Γ.X}, Ext Δ Γ g → ∀ {a : WFn m.h Δ}, Counted m Δ a →
    (∀ y, m.stream.member (p (g y)) (a y)) →
    ∀ {P : Δ.X → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {h : Θ.X → Δ.X}, Ext Θ Δ h → ∀ {b : WFn m.h Θ},
        WordDef m Θ b → Pred m.O Θ (fun z => P (h z) (b z))) →
      Pred m.O Δ (fun y => P y (f (g y) (a y)))

variable {p r q : WFn m.h Γ} {f : Γ.X → Map m}

theorem Reads.lift (hf : Reads m Γ p f) (e : Ext Δ Γ g) :
    Reads m Δ (fun y => p (g y)) (fun y => f (g y)) :=
  fun {_ _} h => hf (e.comp h)

theorem Reads.all (hf : Reads m Γ p f) (hp : Counted m Γ p)
    {P : Γ.X → m.R.Word → m.R.Word → Prop}
    (h : ∀ {Δ : Ctx m.D} {g : Δ.X → Γ.X}, Ext Δ Γ g → ∀ {a b : WFn m.h Δ},
      Counted m Δ a → WordDef m Δ b → Pred m.O Δ (fun y => P (g y) (a y) (b y))) :
    Pred m.O Γ (fun x => ∀ a, m.stream.member (p x) a → P x a (f x a)) := by
  refine (hp.eachSegment (F := fun x _ a =>
    ¬(m.stream.member (p x) a ∧ ¬P x a (f x a))) ?_).congr ?_
  · intro Δ g e _ a _ ha
    let B (y : Δ.X) := m.stream.member (p (g y)) (a y)
    have hb : Pred m.O Δ B := (hp.toWordDef.lift e).member ha.toWordDef
    apply Pred.neg
    apply hb.guard
    let k := Δ.subExt B
    apply hf (e.comp k) (ha.lift k) (fun y => y.property)
      (P := fun y b => ¬P (g y.val) (a y.val) b)
    intro Θ t d b hB
    exact (h (e.comp (k.comp d)) (ha.lift (k.comp d)) hB).neg
  intro x
  constructor
  · rintro H a ⟨r,s⟩
    exact Classical.byContradiction fun bad => H r a s ⟨⟨r,s⟩,bad⟩
  · rintro H r a _ ⟨u,b⟩
    exact b (H a u)

theorem Reads.covers (hf : Reads m Γ p f) (hp : Counted m Γ p)
    (hr : WordDef m Γ r) (hq : WordDef m Γ q) :
    Pred m.O Γ (fun x => Covers (f x) (p x) (r x) (q x)) := by
  apply Pred.and
  · apply hf.all hp (P := fun x a b => m.stream.member (r x) a → m.stream.member (q x) b)
    intro Δ t e a b ha hb
    exact ((hr.lift e).member ha.toWordDef).imp ((hq.lift e).member hb)
  · apply hf.all hp (P := fun x a u => ∀ b, m.stream.member (p x) b →
      m.stream.member (r x) (arrow a b) → m.stream.member (q x) (arrow u (f x b)))
    intro Δ t e a u ha hu
    apply Reads.all (hf.lift e) (hp.lift e) (P := fun y b v =>
      m.stream.member (r (t y)) (arrow (a y) b) → m.stream.member (q (t y)) (arrow (u y) v))
    intro Θ s d b v hb hv
    have imp := WordDef.word m Θ [.imp]
    exact ((hr.lift (e.comp d)).member
      (imp.cat ((ha.toWordDef.lift d).cat hb.toWordDef))).imp
      ((hq.lift (e.comp d)).member (imp.cat ((hu.lift d).cat hv)))

end
end SIT.Sharp.Recast.Chronological
