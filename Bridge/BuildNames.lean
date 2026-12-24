import Bridge.Pieces
import Bridge.BuildDef
import Bridge.NameGraph

/-! # A fixed name graph for every description and replay slot -/
namespace SIT.Sharp.Recast.Names
variable [View]
open FragDef Semantics
variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
    {z b r : m.D} {Z B R : Fn Γ}

theorem Graph.binds (W : List Nat) (hz : Num m.O Γ Z) (hb : Num m.O Γ B)
    (hr : Num m.O Γ R) (g : ∀ y, Budget.Block m.h (m.O.len (Z y)) (B y) (R y)) :
    Build.Binds m Γ (fun y => Graph W m (Z y) (B y) (R y)) := by
  intro Δ s e a ha G hG
  exact Graph.bind (m := m) (G := G) W (hz.lift e) (hb.lift e) (hr.lift e)
    ha (fun y => g (s y)) hG

theorem Graph.functional (g : Budget.Block m.h (m.O.len z) b r) (W : List Nat) :
    Build.Functional (Graph W m z b r) :=
  fun {_ _ _} => Graph.unique g

theorem Graph.names (g : Budget.Block m.h (m.O.len z) b r) (W : List Nat)
    (p : m.R.Word) (hp : m.O.le (m.O.len (m.O.len p.code)) b) :
    Build.Names (Graph W m z b r) (layout W).rate p := by
  intro a hn ha
  obtain ⟨v,h⟩ := Graph.total g W hn (m.R.trans ha (size_bound p)) hp
  exact ⟨v,h,h.bound g⟩

/-- Choose the three numerical parameters once, then expose both their
sharp definitions and their uniform specification to the continuation.
All name occurrences use the same relation and the same standard rate. -/
theorem withGraph (hx : Γ.sat σ x) (p : m.R.Word) (W : List Nat) {Q : Prop}
    (k : ∀ {Δ : Ctx m.D} {s : Δ.X → Γ.X}, Ext Δ Γ s →
      ∀ {τ : Val m.D} {y : Δ.X}, Δ.sat τ y → s y = x →
      ∀ z b r, Num m.O Δ (fun _ => z) → Num m.O Δ (fun _ => b) → Num m.O Δ (fun _ => r) →
        Budget.Block m.h (m.O.len z) b r → m.O.le (m.O.len (m.O.len p.code)) b →
        Build.Binds m Δ (fun _ => Graph W m z b r) → Build.Functional (Graph W m z b r) →
        Build.Names (Graph W m z b r) (layout W).rate p → Q) : Q := by
  obtain ⟨z,b,r,g,_,bound⟩ := Sharp.Names.reserve m.h p.code 0
  apply Ctx.withNum (R := m.O) hx z
  intro Δ s e _ _ hy ey hz
  apply Ctx.withNum (R := m.O) hy b
  intro Θ t f _ _ hv ev hb
  apply Ctx.withNum (R := m.O) hv r
  intro Ψ u h _ _ hw ew hr
  let l := f.comp h
  exact k (e.comp l) hw ((congrArg s ((congrArg t ew).trans ev)).trans ey) z b r
    (hz.lift l) (hb.lift h) hr g bound
    (Graph.binds (m := m) W (hz.lift l) (hb.lift h) hr (fun _ => g))
    (Graph.functional g W) (Graph.names g W p bound)

end SIT.Sharp.Recast.Names
