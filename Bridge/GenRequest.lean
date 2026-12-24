import Bridge.Request
import Bridge.CertNames

/-!
# One name request for each universal-quantifier root

The reader tests the literal header, then a name prefix. It defaults
to the shortest variable if this test fails. No condition on the body
of the quantifier is required.
-/
namespace SIT.Sharp.Recast.Names
variable [View]
open FragDef Semantics
noncomputable section
variable {m : World} {Γ : Ctx m.D} {B x y : m.R.Word} {A : WFn m.h Γ}

def atBinder (B x : m.R.Word) := x.isName ∧ ∃ y, B = m.R.word [.all] ⋄ x ⋄ y

def quantifier (B : m.R.Word) (r : Request m) :=
  (∃ x, atBinder B x ∧ r=(x,x)) ∨
  ((¬∃ x, atBinder B x) ∧ r=(m.R.word [.v],m.R.word [.v]))

omit [View] in
theorem atBinder.unique (h : atBinder B x) (g : atBinder B y) : x=y := by
  obtain ⟨a,e⟩ := h.2
  obtain ⟨b,f⟩ := g.2
  exact (FragWord.Word.name_prefix m.ind h.1 g.1 (m.stream.leftCancel (e.symm.trans f))).1

omit [View] in
theorem atBinder.bind (ha : WordDef m Γ A) {P : Γ.X → m.R.Word → Prop}
    (hp : Build.OnWords m Γ P) :
    Pred m.O Γ (fun y => ∃ x, atBinder (A y) x ∧ P y x) := by
  refine (ha.subword (G := fun y a x _ => a=m.R.word [.all] ∧ x.isName ∧ P y x) ?_).congr ?_
  · intro Δ _ e a x b h hx _
    exact (h.eq (WordDef.word m Δ [.all])).and (hx.isName.and (hp e hx))
  · intro z
    constructor
    · rintro ⟨a,x,b,g,rfl,n,k⟩
      exact ⟨x,⟨n,b,g.trans (assoc ..)⟩,k⟩
    · rintro ⟨x,⟨n,b,g⟩,k⟩
      exact ⟨_,x,b,g.trans (assoc ..).symm,rfl,n,k⟩

omit [View] in
theorem quantifier_asked (B : m.R.Word) : Asked B (quantifier B) := by
  constructor
  · by_cases e : ∃ x, atBinder B x
    · obtain ⟨x,h⟩ := e
      exact ⟨_,.inl ⟨x,h,rfl⟩⟩
    exact ⟨_,.inr ⟨e,rfl⟩⟩
  · rintro _ _ (⟨x,h,rfl⟩|⟨no,rfl⟩) (⟨y,g,rfl⟩|⟨none,rfl⟩)
    · rw [h.unique g]
    · exact (none ⟨_,h⟩).elim
    · exact (no ⟨_,g⟩).elim
    · rfl
  · rintro _ (⟨x,⟨h,y,e⟩,rfl⟩|⟨_,rfl⟩)
    · have le := Slots.size_le_of_occurs (a := B) (b := x) ⟨_,_,e⟩
      have b := m.h.discrete.trans le (le_add m.h _ m.O.one)
      exact ⟨h,h,b,b⟩
    exact ReadyRequest.default _

omit [View] in
theorem quantifier_reader (ha : WordDef m Γ A) :
    Reader m Γ (fun y => quantifier (A y)) := by
  intro Δ f e F hF
  have h := ha.lift e
  have none := atBinder.bind h (P := fun _ x => x=x)
    (fun {_ _} _ {_} hx => hx.eq hx)
  have z := WordDef.word m Δ [.v]
  have t : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  refine ((atBinder.bind h (P := fun y x => F y (x,x)) (fun {_ _} l {_} hx =>
    hF l hx hx)).or (none.neg.and (hF t z z))).congr ?_
  intro y
  simp only [and_true]
  constructor
  · rintro (⟨x,b,v⟩|⟨no,v⟩)
    · exact ⟨_,.inl ⟨x,b,rfl⟩,v⟩
    exact ⟨_,.inr ⟨no,rfl⟩,v⟩
  · rintro ⟨r,⟨x,b,rfl⟩|⟨no,rfl⟩,v⟩
    · exact .inl ⟨x,b,v⟩
    exact .inr ⟨no,v⟩

end
end SIT.Sharp.Recast.Names
