import SIT.SharpGridTape
/-! # Sharp indexed row readers with additional input parameters -/
namespace SIT.Sharp.GridTape
open FragDef
def Dynamic (m : World) (Γ : Ctx m.D) (T : Γ.X → m.D → m.R.Word → Prop) :=
  ∀ {Δ : Ctx m.D} {f : Δ.X → Γ.X}, Ext Δ Γ f → ∀ {i : Fn Δ}, Num m.O Δ i →
    ∀ {F : Δ.X → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {g : Θ.X → Δ.X}, Ext Θ Δ g → ∀ {V : WFn m.h Θ},
        WordDef m Θ V → Pred m.O Θ (fun y => F (g y) (V y))) →
      Pred m.O Δ (fun y => ∃ v, T (f y) (i y) v ∧ F y v)
end SIT.Sharp.GridTape
