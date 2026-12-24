import SIT.Standard
import SIT.Validity
import SIT.Terms

/-! Uniform definability with arbitrary extra model parameters. -/
namespace SIT.Rep
open Semantics Form

structure Ctx where
  X : Type
  names : List Nat
  sat : ∀ {D : Type} {M : Str D}, Standard M → Val D → X → Prop
  localize : ∀ {D : Type} {M : Str D} {s : Standard M} {σ τ : Val D} {x : X},
    sat s σ x → (∀ i ∈ names, τ i = σ i) → sat s τ x

variable {Γ Δ Θ : Ctx}

structure Ext (Δ Γ : Ctx) (r : Δ.X → Γ.X) : Prop where
  sub : ∀ i ∈ Γ.names, i ∈ Δ.names
  map : ∀ {D : Type} {M : Str D} {s : Standard M} {σ : Val D} {x : Δ.X},
    Δ.sat s σ x → Γ.sat s σ (r x)

def Pred (Γ : Ctx) (p : Γ.X → Prop) : Prop :=
  ∃ a : Fm, a.WF ∧ (∀ i, i ∉ Γ.names → a.Fresh i) ∧
    ∀ {D : Type} {M : Str D} (s : Standard M) (σ : Val D) (x : Γ.X),
      Γ.sat s σ x → (M.sat σ a ↔ p x)

def Num (Γ : Ctx) (f : Γ.X → Nat) : Prop :=
  ∀ y : Nat, y ∉ Γ.names → ∃ a : Fm, a.WF ∧ (∀ i, i ∉ y :: Γ.names → a.Fresh i) ∧
    ∀ {D : Type} {M : Str D} (s : Standard M) (σ : Val D) (x : Γ.X),
      Γ.sat s σ x → (M.sat σ a ↔ σ y = s.emb (f x))

variable {r : Δ.X → Γ.X} {g : Θ.X → Δ.X}
    {p q : Γ.X → Prop} {a c : Γ.X → Nat}

theorem Ext.comp (h : Ext Δ Γ r) (k : Ext Θ Δ g) : Ext Θ Γ (fun x => r (g x)) :=
  ⟨fun i hi => k.sub _ (h.sub i hi), fun hx => h.map (k.map hx)⟩

theorem Num.lift (ha : Num Γ a) (h : Ext Δ Γ r) : Num Δ (fun x => a (r x)) := by
  intro y hy
  obtain ⟨f,w,v,t⟩ := ha y (fun e => hy (h.sub _ e))
  refine ⟨f,w, fun i hi => v _ ?_, fun s σ x he => t s σ _ (h.map he)⟩
  exact fun e => hi (List.mem_cons.mp e |>.imp_right (h.sub i) |> List.mem_cons.mpr)

theorem Pred.lift (ha : Pred Γ p) (h : Ext Δ Γ r) : Pred Δ (fun x => p (r x)) := by
  obtain ⟨f,w,v,t⟩ := ha
  exact ⟨f,w, fun i hi => v _ (fun e => hi (h.sub i e)), fun s σ x he => t s σ _ (h.map he)⟩

end SIT.Rep
