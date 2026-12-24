import SIT.WordModel
import SIT.Terms
import SIT.Validity

/-! First-order definability uniform over all models, with arbitrary parameters. -/
namespace SIT.Param
open Semantics Form

structure Model where
  D : Type
  M : Str D
  R : RingOps M
  ind : M.Induction

structure Ctx where
  X : Model → Type
  names : List Nat
  sat : ∀ m, Val m.D → X m → Prop
  localize : ∀ {m : Model} {σ τ : Val m.D} {x : X m},
    sat m σ x → (∀ i ∈ names, τ i = σ i) → sat m τ x

abbrev Fun (Γ : Ctx) := ∀ m, Γ.X m → m.D
abbrev Rel (Γ : Ctx) := ∀ m, Γ.X m → Prop
abbrev Proj (Δ Γ : Ctx) := ∀ m, Δ.X m → Γ.X m

structure Ext (Δ Γ : Ctx) (r : Proj Δ Γ) : Prop where
  sub : ∀ i ∈ Γ.names, i ∈ Δ.names
  map : ∀ {m : Model} {σ : Val m.D} {x : Δ.X m},
    Δ.sat m σ x → Γ.sat m σ (r m x)

def Pred (Γ : Ctx) (p : Rel Γ) : Prop :=
  ∃ a : Fm, a.WF ∧ (∀ i, i ∉ Γ.names → a.Fresh i) ∧
    ∀ (m : Model) (σ : Val m.D) (x : Γ.X m),
      Γ.sat m σ x → (m.M.sat σ a ↔ p m x)

def Num (Γ : Ctx) (f : Fun Γ) : Prop :=
  ∀ y : Nat, y ∉ Γ.names → ∃ a : Fm, a.WF ∧ (∀ i, i ∉ y :: Γ.names → a.Fresh i) ∧
    ∀ (m : Model) (σ : Val m.D) (x : Γ.X m),
      Γ.sat m σ x → (m.M.sat σ a ↔ σ y = f m x)

variable {Γ Δ Θ : Ctx} {r : Proj Δ Γ} {g : Proj Θ Δ}
    {p q : Rel Γ} {a c : Fun Γ}

theorem Ext.comp (h : Ext Δ Γ r) (k : Ext Θ Δ g) : Ext Θ Γ (fun m x => r m (g m x)) :=
  ⟨fun i hi => k.sub _ (h.sub i hi), fun hx => h.map (k.map hx)⟩

theorem Num.lift (ha : Num Γ a) (h : Ext Δ Γ r) : Num Δ (fun m x => a m (r m x)) := by
  intro y hy
  obtain ⟨f,w,v,t⟩ := ha y (fun e => hy (h.sub _ e))
  refine ⟨f,w, fun i hi => v _ ?_, fun s σ x he => t s σ _ (h.map he)⟩
  exact fun e => hi (List.mem_cons.mp e |>.imp_right (h.sub i) |> List.mem_cons.mpr)

theorem Pred.lift (ha : Pred Γ p) (h : Ext Δ Γ r) : Pred Δ (fun m x => p m (r m x)) := by
  obtain ⟨f,w,v,t⟩ := ha
  exact ⟨f,w, fun i hi => v _ (fun e => hi (h.sub i e)), fun s σ x he => t s σ _ (h.map he)⟩

end SIT.Param
