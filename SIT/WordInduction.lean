import SIT.UniformCat
import SIT.Extrema

/-!
# Bounded strong induction over words of an arithmetic model

At stage `d` the induction assertion quantifies over words of scale at
most `d`, with a separate cutoff supplied by the application. The only
induction on arithmetic elements is the strong bounded scheme.
-/

namespace SIT.UniformB
open Semantics
open Param (Model Ctx Ext Proj Fun WFun)

/-- Strong induction in a context with arbitrary named parameters. -/
theorem wordInductionCtx {Γ : Ctx} (k : Constants Γ) {n : Fun Γ} (hn : Num Γ n)
    (h0 : 0 ∉ Γ.names) {P : ∀ m, Γ.X m → m.R.Word → Prop}
    (defP : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {w : WFun Δ},
      WNum Δ w → Pred Δ (fun m x => P m (ρ m x) (w m x)))
    (m : Model) (σ : Val m.D) (x : Γ.X m) (hx : Γ.sat m σ x)
    (step : ∀ w : m.R.Word, m.M.le w.scale (n m x) →
      (∀ v : m.R.Word, m.R.LT v.scale w.scale → P m x v) → P m x w) :
    ∀ w : m.R.Word, m.M.le w.scale (n m x) → P m x w := by
  have h : Pred (Γ.push 0) (fun s y => ∀ w : s.R.Word, s.M.le w.scale y.2 →
      s.M.le w.scale (n s y.1) → P s y.1 w) := by
    apply Pred.allWord (k.lift (Γ.extPush 0)) (numPush Γ 0 (by decide))
    intro Δ ρ e w hw
    have f := (Γ.extPush 0).comp e
    exact (hw.scale.le (hn.lift f)).imp (defP f hw)
  obtain ⟨a,b,h1,_,sat⟩ := h
  have all : ∀ d, ∀ w : m.R.Word, m.M.le w.scale d →
      m.M.le w.scale (n m x) → P m x w := by
    apply m.R.strong_bounded m.ind σ a b h1 (fun d => sat _ _ _ (Ctx.inj hx h0 d))
    intro d ih w hd hn'
    apply step w hn'
    intro v hlt
    exact ih v.scale (m.R.lt_of_lt_of_le hlt hd) v (m.R.refl _)
      (m.R.trans (m.R.le_of_lt hlt) hn')
  exact fun w => all w.scale w (m.R.refl _)

/-- A fixed context for the radix and symbol parameters. -/
def digits : Ctx where
  X _ := Unit
  names := (List.range 17).map (· + 2)
  sat m σ _ := ∀ i : Nat, i ≤ 16 → σ (i + 2) = m.R.emb i
  localize h e := fun i hi => (e (i + 2)
    (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)).trans (h i hi)

theorem digits.num (i : Nat) (hi : i ≤ 16) : Num digits (fun m _ => m.R.emb i) :=
  ⟨i+2, List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,
    by omega, fun _ _ _ h => h i hi⟩

theorem digits.k : Constants digits :=
  ⟨num 0 (by decide), num 1 (by decide), num 2 (by decide),
    num 15 (by decide), num 16 (by decide), num 13 (by decide)⟩

def digits.val (m : Model) : Val m.D := fun i => m.R.emb (i - 2)

theorem digits.satVal (m : Model) : digits.sat m (val m) () :=
  fun _ _ => rfl

/-- Strong induction with one extra arbitrary parameter, the scale cutoff. -/
theorem wordInduction {P : ∀ m : Model, m.D → m.R.Word → Prop}
    (defP : ∀ {Γ : Ctx} {n : Fun Γ} {w : WFun Γ}, Constants Γ → Num Γ n →
      WNum Γ w → Pred Γ (fun m x => P m (n m x) (w m x)))
    (m : Model) (n : m.D)
    (step : ∀ w : m.R.Word, m.M.le w.scale n →
      (∀ v : m.R.Word, m.R.LT v.scale w.scale → P m n v) → P m n w) :
    ∀ w : m.R.Word, m.M.le w.scale n → P m n w := by
  let e := digits.extPush 19
  have hn := numPush digits 19 (by decide)
  apply wordInductionCtx (digits.k.lift e) hn (by decide)
    (P := fun s x => P s x.2) _ m _ ((),n)
    (Ctx.inj (digits.satVal m) (by decide) n) step
  intro Δ ρ f w hw
  exact defP (digits.k.lift (e.comp f)) (hn.lift f) hw

end SIT.UniformB
