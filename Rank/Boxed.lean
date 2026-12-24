import Rank.Jump

/-!
# Bounded graphs on finite products in exponentially closed arithmetic
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} 


/-- Assumed only of the ambient arithmetic. -/
class Wide (m : Engine) : Prop where
  upper : m.Upper
  short : ∀ x : m.X, Small x

theorem short [Wide m] (x : m.X) : Small x := Wide.short x
abbrev level (m : Engine) [Wide m] : m.Upper := Wide.upper

class Boxed (m : Engine) (A : Type) where
  cap : m.X → A → Prop
  mono : ∀ {a b x}, a ≤ b → cap a x → cap b x

abbrev Cap {A : Type} [Boxed m A] (v : m.X) (x : A) := Boxed.cap v x
instance : Boxed m m.X := ⟨(fun b x => x ≤ b),fun h b => b.trans h⟩
instance {A B : Type} [Boxed m A] [Boxed m B] : Boxed m (A × B) where
  cap b x := Cap b x.1 ∧ Cap b x.2
  mono h e := ⟨Boxed.mono h e.1,Boxed.mono h e.2⟩

variable {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {f g : A → m.X} {P Q : A → Prop} {k n l x y z i j : m.X}

def E (m : Engine) {A : Type} [Variables m A] [Boxed m A] (P : A → Prop) :=
  ∀ b : m.X, ∃ p, m.Scan p ∧ ∀ x, Cap b x → (p x ↔ P x)

def Dfn (m : Engine) {A : Type} [Variables m A] [Boxed m A] (f : A → m.X) :=
  ∀ b : m.X, ∃ (v : m.X) (p : A × m.X → Prop), m.Scan p ∧
    ∀ x, Cap b x → f x ≤ v ∧ ∀ y, p (x,y) ↔ f x=y

theorem E.congr (h : m.E P) (e : ∀ x, P x ↔ Q x) : m.E Q :=
  (funext (fun x => propext (e x)) : P=Q) ▸ h

theorem E.neg (h : m.E P) : m.E (fun x => ¬P x) := by
  intro b; obtain ⟨p,h,g⟩ := h b
  exact ⟨_,h.neg,fun x u => not_congr (g x u)⟩

theorem E.and (h : m.E P) (j : m.E Q) : m.E (fun x => P x ∧ Q x) := by
  intro b; obtain ⟨p,h,g⟩ := h b; obtain ⟨q,j,k⟩ := j b
  exact ⟨_,h.and j,fun x u => and_congr (g x u) (k x u)⟩

theorem E.or (h : m.E P) (j : m.E Q) : m.E (fun x => P x ∨ Q x) := by
  intro b; obtain ⟨p,h,g⟩ := h b; obtain ⟨q,j,k⟩ := j b
  exact ⟨_,h.or j,fun x u => or_congr (g x u) (k x u)⟩

theorem E.imp (h : m.E P) (j : m.E Q) : m.E (fun x => P x → Q x) := by
  intro b; obtain ⟨p,h,g⟩ := h b; obtain ⟨q,j,k⟩ := j b
  exact ⟨_,h.imp j,fun x u => imp_congr (g x u) (k x u)⟩

theorem E.iff (h : m.E P) (j : m.E Q) : m.E (fun x => P x ↔ Q x) := by
  intro b; obtain ⟨p,h,g⟩ := h b; obtain ⟨q,j,k⟩ := j b
  exact ⟨_,h.iff j,fun x u => iff_congr (g x u) (k x u)⟩

theorem Scan.elem (h : m.Scan P) : m.E P := fun _ => ⟨_,h,fun _ _ => Iff.rfl⟩

theorem E.lift (h : m.E P) : m.E (fun x : A × B => P x.1) := by
  intro b; obtain ⟨p,h,g⟩ := h b
  exact ⟨_,h.lift,fun x u => g x.1 u.1⟩

theorem Dfn.const (v : m.X) : m.Dfn (fun _ : A => v) :=
  fun _ => ⟨v,_,(Local.fixed v).eq (Local.last _),fun _ _ => ⟨le_rfl,fun _ => Iff.rfl⟩⟩

def Part (m : Engine) {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
    (u : A → B) := m.View u ∧ ∀ (b : m.X) x, Cap b x → Cap b (u x)
theorem Part.id (m : Engine) {A : Type} [Variables m A] [Boxed m A] : m.Part (fun x : A => x) := ⟨.id _,fun _ _ h => h⟩
theorem Part.fst {C : Type} [Variables m C] [Boxed m C] {u : C → A × B} (h : m.Part u) :
    m.Part (fun x => (u x).1) := ⟨h.1.fst,fun b x k => (h.2 b x k).1⟩
theorem Part.snd {C : Type} [Variables m C] [Boxed m C] {u : C → A × B} (h : m.Part u) :
    m.Part (fun x => (u x).2) := ⟨h.1.snd,fun b x k => (h.2 b x k).2⟩
theorem Part.term (h : m.Part f) : m.Dfn f :=
  fun b => ⟨b,_,h.1.term.lift.eq (Local.last _),fun x u => ⟨h.2 b x u,fun _ => Iff.rfl⟩⟩

theorem Dfn.along {u : B → A} (h : m.Dfn f) (r : m.Part u) : m.Dfn (fun y => f (u y)) := by
  intro b; obtain ⟨v,p,⟨s,t⟩,g⟩ := h b
  refine ⟨v,fun y => p (u y.1,y.2),⟨s,?_⟩,fun x h => g _ (r.2 b x h)⟩
  intro Γ y c k
  exact t Γ (fun z => (u (y z).1,(y z).2)) c ⟨r.1 Γ _ k.1,k.2⟩

theorem Dfn.lift (h : m.Dfn f) : m.Dfn (fun y : A × B => f y.1) :=
  h.along (Part.id m).fst


end
end Rank.Engine

