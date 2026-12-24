import Rank.LedgerAsk
/-! # Exact matching, including nonstandard axiom substitutions -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}


open ModelSchema (Kind Expr extend)
open FragCheck.Pattern (test Occurs guarded)
variable [Engine.Wide m] {L : MarksOn m} {x y : T m}
  {ρ : ℕ → T m} {σ : ℕ → m.X}

theorem exact_expr (h : ∀ i, σ i = (ρ i).code) (e : Expr) :
    assemble σ e = (Sharp.Matcher.expr (W0 m) ρ e).code := by
  induction e with
  | arg i => exact h i
  | lit ts => exact literal m ts
  | tag d _ ih => rw [assemble,ih,literal,join_code]; rfl
  | cat _ _ u v => rw [assemble,u,v,join_code]; rfl

theorem asks_true
    (yes : ∀ k a, L (sticker k) a → ∃ w : T m, a=w.code ∧ test (Sharp.Syntax.exam (W0 m)) k w)
    (h : ∀ i, σ i = (ρ i).code) (q : ModelSchema.Query)
    (a : asks L x.code σ q) :
    Sharp.Matcher.run (Sharp.Syntax.exam (W0 m)) x ρ q := by
  induction q generalizing σ ρ with
  | bind k q ih =>
    obtain ⟨i,_,u,e,t⟩ := a
    obtain ⟨w,rfl,v⟩ := yes k i e
    refine ⟨w,u,v,ih (σ := extend σ w.code) ?_ t⟩
    rintro (_|i)
    · rfl
    exact h i
  | either _ _ u v => exact Or.imp (u h) (v h) a
  | both _ _ u v => exact ⟨u h a.1,v h a.2⟩
  | different i j =>
    intro e
    exact a ((h i).trans ((eqcode.mp e).trans (h j).symm))
  | matchWord e => exact eqcode.mpr ((exact_expr h e).symm.trans a)
  | basic =>
    obtain ⟨B,e,t⟩ := a
    exact ⟨B,e,eqcode.mpr ((literal m (word B)).symm.trans t)⟩

theorem asks_complete
    (yes : ∀ k (w : T m), Occurs (S0 m) w x → test (Sharp.Syntax.exam (W0 m)) k w →
      L 0 w.code ∧ L (sticker k) w.code)
    (h : ∀ i, σ i = (ρ i).code) (q : ModelSchema.Query) (g : guarded q)
    (a : Sharp.Matcher.run (Sharp.Syntax.exam (W0 m)) x ρ q) :
    asks L x.code σ q := by
  induction q generalizing σ ρ with
  | bind k q ih =>
    rw [guarded,Bool.and_eq_true] at g
    obtain ⟨w,u,e,t⟩ := a
    have j := Sharp.Matcher.run_contains g.1 t
    obtain ⟨l,r⟩ := yes k w j e
    refine ⟨w.code,l,u,r,ih (ρ := extend ρ w) ?_ g.2 t⟩
    rintro (_|i)
    · rfl
    exact h i
  | either _ _ u v =>
    rw [guarded,Bool.and_eq_true] at g
    exact Or.imp (u h g.1) (v h g.2) a
  | both _ _ u v =>
    rw [guarded,Bool.and_eq_true] at g
    exact ⟨u h g.1 a.1,v h g.2 a.2⟩
  | different i j =>
    intro e
    exact a (eqcode.mpr ((h i).symm.trans (e.trans (h j))))
  | matchWord e => exact (exact_expr h e).trans (eqcode.mp a)
  | basic =>
    obtain ⟨B,e,t⟩ := a
    exact ⟨B,e,(literal m (word B)).trans (eqcode.mp t)⟩

end
end Rank.Gap.Check

