import SIT.ParamPred

/-! Bounded formulas interpreted inside one arithmetic structure.
The variable 1 is reserved for the induction scheme. -/
namespace SIT.Local
open Semantics Form

structure Ctx (m : Param.Model) where
  X : Type
  names : List Nat
  sat : Val m.D → X → Prop
  localize : ∀ {σ τ : Val m.D} {x : X},
    sat σ x → (∀ i ∈ names, τ i = σ i) → sat τ x

variable {m : Param.Model} {Γ Δ Θ : Ctx m}

structure Ext (Δ Γ : Ctx m) (r : Δ.X → Γ.X) : Prop where
  sub : ∀ i ∈ Γ.names, i ∈ Δ.names
  map : ∀ {σ : Val m.D} {x : Δ.X}, Δ.sat σ x → Γ.sat σ (r x)

def Pred (Γ : Ctx m) (p : Γ.X → Prop) : Prop :=
  ∃ a : Fm, a.bounded = true ∧ 1 ∉ a.vars ∧ (∀ i, i ∉ Γ.names → a.Fresh i) ∧
    ∀ σ x, Γ.sat σ x → (m.M.sat σ a ↔ p x)

def Num (Γ : Ctx m) (f : Γ.X → m.D) : Prop :=
  ∃ i ∈ Γ.names, i ≠ 1 ∧ ∀ σ x, Γ.sat σ x → σ i = f x

variable {r : Δ.X → Γ.X} {g : Θ.X → Δ.X} {p q : Γ.X → Prop} {a b c : Γ.X → m.D}

theorem Ext.comp (h : Ext Δ Γ r) (k : Ext Θ Δ g) : Ext Θ Γ (fun x => r (g x)) :=
  ⟨fun i hi => k.sub _ (h.sub i hi), fun hx => h.map (k.map hx)⟩

theorem Num.lift (ha : Num Γ a) (h : Ext Δ Γ r) : Num Δ (fun x => a (r x)) := by
  obtain ⟨i,hi,e,t⟩ := ha
  exact ⟨i,h.sub i hi,e,fun σ x he => t σ _ (h.map he)⟩

theorem Pred.lift (ha : Pred Γ p) (h : Ext Δ Γ r) : Pred Δ (fun x => p (r x)) := by
  obtain ⟨f,w,u,v,t⟩ := ha
  exact ⟨f,w,u,fun i hi => v _ (fun e => hi (h.sub i e)),fun σ x he => t σ _ (h.map he)⟩

end SIT.Local
