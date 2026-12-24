import SIT.SharpReplayStep
import SIT.SharpIntervalChecker

/-!
# Selecting line justifications by sharp tests in the counted input

Use the axiom test first, then generalization and finally MP. MP needs
no stored witness. Its output is the same single line for every choice
of major premise. The cache test only needs a pair when both its operands
are themselves printed lines of the input.
-/
namespace SIT.Sharp.Chronological
open FragDef
variable {m : World} {Γ : Ctx m.D}
noncomputable section

def Axiom (a : m.R.Word) := (L m).ax a
def Gen (r a x b : m.R.Word) :=
  ¬ Axiom a ∧ x.isName ∧ m.stream.member r b ∧ a = m.R.word [.all] ⋄ x ⋄ b
def Apply (r a : m.R.Word) := ¬ Axiom a ∧ ¬∃ x b, Gen r a x b
def Pair (p a b c : m.R.Word) :=
  m.stream.member p b ∧ m.stream.member p c ∧ arrow b c = a

section
variable {p r a b c x y : m.R.Word}

theorem Gen.unique (h : Gen r a x b) (g : Gen r a y c) : x=y ∧ b=c :=
  FragWord.Word.name_prefix m.ind h.2.1 g.2.1
    (m.stream.leftCancel (h.2.2.2.symm.trans g.2.2.2))

theorem Pair.unique {u v : m.R.Word} (hp : ValidPrefix p)
    (h : Pair p a b c) (g : Pair p a u v) : b=u ∧ c=v :=
  (form_of_member hp h.1).prefix (form_of_member hp g.1)
    (m.stream.leftCancel (h.2.2.trans g.2.2.symm))

theorem Apply.premises (h : Apply r a) (ok : m.stream.ok (L m) r a) :
    ∃ b, m.stream.member r b ∧ m.stream.member r (arrow b a) := by
  rcases ok.2 with ax|mp|⟨x,b,n,g,v⟩
  · exact (h.1 ax).elim
  · exact mp
  · exact (h.2 ⟨x,b,h.1,n,g,v⟩).elim

theorem choose (r a : m.R.Word) : Axiom a ∨ (∃ x b, Gen r a x b) ∨ Apply r a := by
  by_cases ax : Axiom a
  · exact .inl ax
  by_cases g : ∃ x b, Gen r a x b
  · exact .inr (.inl g)
  exact .inr (.inr ⟨ax,g⟩)
end

variable {p r a b x : WFn m.h Γ} {P : Γ.X → m.R.Word → m.R.Word → Prop}

theorem Axiom.defn (ha : Counted m Γ a) : Pred m.O Γ (fun y => Axiom (a y)) :=
  Syntax.localDefined.ax ha

theorem Gen.defn (hr : Counted m Γ r) (ha : Counted m Γ a)
    (hx : WordDef m Γ x) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun y => Gen (r y) (a y) (x y) (b y)) :=
  (Axiom.defn ha).neg.and (hx.isName.and ((hr.toWordDef.member hb).and
    (ha.toWordDef.eq ((WordDef.word m Γ [.all]).cat (hx.cat hb)))))

theorem Pair.defn (hp : Counted m Γ p) (ha : Counted m Γ a)
    (hx : WordDef m Γ x) (hb : WordDef m Γ b) :
    Pred m.O Γ (fun y => Pair (p y) (a y) (x y) (b y)) :=
  (hp.toWordDef.member hx).and ((hp.toWordDef.member hb).and
    (((WordDef.word m Γ [.imp]).cat (hx.cat hb)).eq ha.toWordDef))

theorem Gen.bindOn (hr : Counted m Γ r) (ha : Counted m Γ a)
    (test : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {x b : WFn m.h Δ},
      Counted m Δ x → Counted m Δ b → (∀ y, Gen (r (s y)) (a (s y)) (x y) (b y)) →
      Pred m.O Δ (fun y => P (s y) (x y) (b y))) :
    Pred m.O Γ (fun y => ∃ x b, Gen (r y) (a y) x b ∧ P y x b) := by
  refine (ha.subword (G := fun y _ x b => Gen (r y) (a y) x b ∧ P y x b) ?_).congr ?_
  · intro Δ s e t x b _ hx hb
    let F := fun y => Gen (r (s y)) (a (s y)) (x y) (b y)
    let i := Δ.subExt F
    apply (Gen.defn (hr.lift e) (ha.lift e) hx.toWordDef hb.toWordDef).guard
    exact test (e.comp i) (hx.lift i) (hb.lift i) (fun y => y.property)
  · intro y
    exact ⟨fun ⟨_,x,b,_,v⟩ => ⟨x,b,v⟩,fun ⟨x,b,g,k⟩ =>
      ⟨_,x,b,g.2.2.2.trans (m.stream.assoc ..).symm,g,k⟩⟩

theorem Pair.bindOn (hp : Counted m Γ p) (ha : Counted m Γ a)
    (test : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {x b : WFn m.h Δ},
      Counted m Δ x → Counted m Δ b → (∀ y, Pair (p (s y)) (a (s y)) (x y) (b y)) →
      Pred m.O Δ (fun y => P (s y) (x y) (b y))) :
    Pred m.O Γ (fun y => ∃ x b, Pair (p y) (a y) x b ∧ P y x b) := by
  refine (ha.subword (G := fun y _ x b => Pair (p y) (a y) x b ∧ P y x b) ?_).congr ?_
  · intro Δ s e t x b _ hx hb
    let F := fun y => Pair (p (s y)) (a (s y)) (x y) (b y)
    let i := Δ.subExt F
    apply (Pair.defn (hp.lift e) (ha.lift e) hx.toWordDef hb.toWordDef).guard
    exact test (e.comp i) (hx.lift i) (hb.lift i) (fun y => y.property)
  · intro y
    exact ⟨fun ⟨_,x,b,_,v⟩ => ⟨x,b,v⟩,fun ⟨x,b,g,k⟩ =>
      ⟨_,x,b,g.2.2.symm.trans (m.stream.assoc ..).symm,g,k⟩⟩

theorem Gen.bind (hr : Counted m Γ r) (ha : Counted m Γ a)
    (test : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {x b : WFn m.h Δ},
      Counted m Δ x → Counted m Δ b → Pred m.O Δ (fun y => P (s y) (x y) (b y))) :
    Pred m.O Γ (fun y => ∃ x b, Gen (r y) (a y) x b ∧ P y x b) :=
  Gen.bindOn hr ha (P := P) fun {_ _} e {_ _} hx hb _ => test e hx hb

theorem Pair.bind (hp : Counted m Γ p) (ha : Counted m Γ a)
    (test : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {x b : WFn m.h Δ},
      Counted m Δ x → Counted m Δ b → Pred m.O Δ (fun y => P (s y) (x y) (b y))) :
    Pred m.O Γ (fun y => ∃ x b, Pair (p y) (a y) x b ∧ P y x b) :=
  Pair.bindOn hp ha (P := P) fun {_ _} e {_ _} hx hb _ => test e hx hb

theorem Apply.defn (hr : Counted m Γ r) (ha : Counted m Γ a) :
    Pred m.O Γ (fun y => Apply (r y) (a y)) := by
  apply (Axiom.defn ha).neg.and
  apply Pred.neg
  exact (Gen.bind hr ha (P := fun _ x _ => x=x) (fun {_ _} _ {_ _} h _ =>
    h.toWordDef.eq h.toWordDef)).congr (by simp)

theorem Pair.none (hp : Counted m Γ p) (ha : Counted m Γ a) :
    Pred m.O Γ (fun y => ¬∃ x b, Pair (p y) (a y) x b) := by
  apply Pred.neg
  exact (Pair.bind hp ha (P := fun _ x _ => x=x) (fun {_ _} _ {_ _} h _ =>
    h.toWordDef.eq h.toWordDef)).congr (by simp)

end
end SIT.Sharp.Chronological
