import Blocks.CorrTotals

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}

theorem nonempty {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Span.nonempty u₀) (Span.nonempty u₁) := by
  unfold Span.nonempty
  exact lt u.start u.stop

theorem first {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁)
    (d : Words.Tok) :
    e.BoolQ (Span.first u₀ p₀ d) (Span.first u₁ p₁ d) := by
  unfold Span.first
  exact token p u.start d

theorem size {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Span.size u₀ i₀) (Span.size u₁ i₁) := by
  unfold Span.size
  exact eq (add u.start i) u.stop

theorem eqSize {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {v₀ : Span written} {v₁ : Span (model R)} (v : e.Cut v₀ v₁) :
    e.BoolQ (Span.eqSize u₀ v₀) (Span.eqSize u₁ v₁) := by
  unfold Span.eqSize
  exact eq (add u.stop v.start) (add v.stop u.start)

theorem same {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁)
    {v₀ : Span written} {v₁ : Span (model R)} (v : e.Cut v₀ v₁) :
    e.BoolQ (Span.same u₀ p₀ v₀) (Span.same u₁ p₁ v₁) := by
  unfold Span.same
  refine both ?_ ?_
  · exact eqSize u v
  refine before p u.stop ?_
  intro d1
  refine imp ?_ ?_
  · exact lt (add ((u.lift d1).start) (arg e d1)) ((u.lift d1).stop)
  exact sameDigit (p.lift d1) (add ((u.lift d1).start) (arg e d1)) (p.lift d1) (add ((v.lift d1).start) (arg e d1))

theorem spells {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁)
    {a₀ : Term} {a₁ : D} (a : e.Num a₀ a₁) :
    e.BoolQ (Span.spells u₀ p₀ a₀) (Span.spells u₁ p₁ a₁) := by
  unfold Span.spells
  refine up p u.stop ?_
  intro d1
  refine both ?_ ?_
  · exact size (u.lift d1) (arg e d1)
  refine both ?_ ?_
  · exact hasLength (a.lift d1) (arg e d1)
  refine both ?_ ?_
  · refine before (p.lift d1) (arg e d1) ?_
    intro d2
    exact sameDigit ((p.lift d1).lift d2) (add (((u.lift d1).lift d2).start) (arg (e.enter d1) d2)) ((a.lift d1).lift d2) (arg (e.enter d1) d2)
  exact tt (e.enter d1)

theorem name {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁) :
    e.BoolQ (Span.name u₀ p₀) (Span.name u₁ p₁) := by
  unfold Span.name
  refine inside p u.stop ?_
  intro d1
  refine both ?_ ?_
  · exact eq (succ (arg e d1)) ((u.lift d1).stop)
  refine both ?_ ?_
  · exact le ((u.lift d1).start) (arg e d1)
  refine both ?_ ?_
  · exact token (p.lift d1) (arg e d1) Words.Tok.v
  refine both ?_ ?_
  · refine window (p.lift d1) ((u.lift d1).start) (arg e d1) ?_
    intro d2
    exact token ((p.lift d1).lift d2) (arg (e.enter d1) d2) Words.Tok.tick
  exact tt (e.enter d1)

theorem head {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁) :
    e.BoolQ (Span.head u₀ p₀) (Span.head u₁ p₁) := by
  unfold Span.head
  refine up p (num e 12) ?_
  intro d1
  refine both ?_ ?_
  · exact le (num (e.enter d1) 2) (arg e d1)
  exact nibble (p.lift d1) ((u.lift d1).start) (arg e d1)

theorem literal {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁)
    (ts : List Words.Tok) :
    e.BoolQ (Span.literal u₀ p₀ ts) (Span.literal u₁ p₁ ts) := by
  unfold Span.literal
  refine both ?_ ?_
  · exact size u (num e ts.length)
  refine every (List.zipIdx ts 0) ?_
  intro d1
  exact token p (offset u.start d1.2) d1.1

theorem expr {u v x y} (p : e.Num u v) (ρ : e.EnvQ x y)
    (a : ModelSchema.Expr) {w z} (k : e.Cut w z) :
    e.BoolQ (Span.expr u x a w) (Span.expr v y a z) := by
  induction a generalizing e w z with
  | arg i => exact same k p (ρ i)
  | lit ts => exact literal k p ts
  | tag t a ih =>
    rw [Span.expr,Span.expr]
    exact both (nonempty k) (both (first k p t) (both (ih p ρ (tail k)) (tt e)))
  | cat a b ih jh =>
    rw [Span.expr,Span.expr]
    apply split k p
    intro d
    exact both (ih (p.lift d) (ρ.lift d) (span (k.start.lift d) (arg e d)))
      (jh (p.lift d) (ρ.lift d) (span (arg e d) (k.stop.lift d)))



theorem distinctBounds {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁) :
    e.BoolQ (Span.distinctBounds u₀ p₀) (Span.distinctBounds u₁ p₁) := by
  unfold Span.distinctBounds
  refine window p u.start u.stop ?_
  intro d1
  refine imp ?_ ?_
  · exact token (p.lift d1) (arg e d1) Words.Tok.bd
  refine between (p.lift d1) (succ (arg e d1)) ((u.lift d1).stop) ?_
  intro d2
  refine between ((p.lift d1).lift d2) (arg (e.enter d1) d2) (((u.lift d1).lift d2).stop) ?_
  intro d3
  refine both ?_ ?_
  · exact name (span (succ (((arg e d1).lift d2).lift d3)) ((arg (e.enter d1) d2).lift d3)) (((p.lift d1).lift d2).lift d3)
  refine both ?_ ?_
  · exact name (span ((arg (e.enter d1) d2).lift d3) (arg ((e.enter d1).enter d2) d3)) (((p.lift d1).lift d2).lift d3)
  refine both ?_ ?_
  · refine neg ?_
    exact eqSize (span (succ (((arg e d1).lift d2).lift d3)) ((arg (e.enter d1) d2).lift d3)) (span ((arg (e.enter d1) d2).lift d3) (arg ((e.enter d1).enter d2) d3))
  exact tt (((e.enter d1).enter d2).enter d3)

theorem noOne {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁) :
    e.BoolQ (Span.noOne u₀ p₀) (Span.noOne u₁ p₁) := by
  unfold Span.noOne
  refine window p u.start u.stop ?_
  intro d1
  refine imp ?_ ?_
  · refine both ?_ ?_
    · exact lt (succ (arg e d1)) ((u.lift d1).stop)
    refine both ?_ ?_
    · exact token (p.lift d1) (arg e d1) Words.Tok.tick
    refine both ?_ ?_
    · exact token (p.lift d1) (succ (arg e d1)) Words.Tok.v
    exact tt (e.enter d1)
  refine between (p.lift d1) ((u.lift d1).start) (arg e d1) ?_
  intro d2
  refine both ?_ ?_
  · exact eq (succ (arg (e.enter d1) d2)) ((arg e d1).lift d2)
  exact token ((p.lift d1).lift d2) (arg (e.enter d1) d2) Words.Tok.tick

theorem balance {r₀ r₁ u₀ u₁} (r : e.Area r₀ r₁) (u : e.Cut u₀ u₁)
    {f : Term → Term → Query} {g : D → D → Prop}
    (h : ∀ (t : Scope R) {i j k m}, t.Num i j → t.Num k m → t.BoolQ (f i k) (g j m)) :
    e.BoolQ (r₀.balance u₀ f) (r₁.balance u₁ g) := by
  unfold Region.balance
  refine up r.data.p r.m ?_
  intro a
  refine up (r.data.p.lift a) (r.m.lift a) ?_
  intro b
  refine up ((r.data.p.lift a).lift b) ((r.m.lift a).lift b) ?_
  intro c
  have R' := ((r.lift a).lift b).lift c
  have U' := ((u.lift a).lift b).lift c
  have x := ((arg e a).lift b).lift c
  have y := (arg (e.enter a) b).lift c
  have z := arg ((e.enter a).enter b) c
  apply both (diff R' .branch U'.start U'.stop x)
  apply both (diff R' .extra U'.start U'.stop y)
  apply both (diff R' .leaf U'.start U'.stop z)
  exact both (h _ (add x y) z) (tt _)

def Meanings (e : Scope R) (f : Bool → Nat → Query) (p : Bool → Nat → Prop) :=
  ∀ s k, e.BoolQ (f s k) (p s k)



theorem form {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.form r₀ u₀) (Region.form r₁ u₁) := by
  unfold Region.form
  refine both ?_ ?_
  · exact nonempty u
  refine both ?_ ?_
  · exact head u r.data.p
  refine both ?_ ?_
  · refine balance r u ?_
    intro t h i j m x y
    exact eq (succ x) y
  refine both ?_ ?_
  · refine window r.data.p u.start u.stop ?_
    intro d2
    refine balance (r.lift d2) (span ((u.lift d2).start) (arg e d2)) ?_
    intro t h i j m x y
    exact le y x
  exact tt e

theorem active {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁) :
    e.BoolQ (Span.active u₀ p₀) (Span.active u₁ p₁) := by
  unfold Span.active
  refine both ?_ ?_
  · exact name u p
  refine either ?_ ?_
  · exact size u (one e)
  exact le (offset u.start 6) u.stop

theorem inputName {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁)
    {x₀ : Span written} {x₁ : Span (model R)} (x : e.Cut x₀ x₁) :
    e.BoolQ (Span.inputName u₀ p₀ x₀) (Span.inputName u₁ p₁ x₁) := by
  unfold Span.inputName
  refine both ?_ ?_
  · exact active u p
  refine neg ?_
  exact eqSize u x

theorem guard {g₀ : Span written} {g₁ : Span (model R)} (g : e.Cut g₀ g₁)
    {p₀ : Term} {p₁ : D} (p : e.Num p₀ p₁)
    {x₀ : Span written} {x₁ : Span (model R)} (x : e.Cut x₀ x₁) :
    e.BoolQ (Span.guard g₀ p₀ x₀) (Span.guard g₁ p₁ x₁) := by
  unfold Span.guard
  refine both ?_ ?_
  · exact active x p
  refine either ?_ ?_
  · exact expr p (env x x x) (ModelSchema.Expr.zeroC (ModelSchema.Expr.arg 0)) g
  refine part g p ?_
  intro d1 w1
  refine both ?_ ?_
  · exact inputName (span ((arg e d1).lift w1) (arg (e.enter d1) w1)) ((p.lift d1).lift w1) ((x.lift d1).lift w1)
  refine either ?_ ?_
  · refine any guards1 ?_
    intro d2
    exact expr ((p.lift d1).lift w1) (env ((x.lift d1).lift w1) (span ((arg e d1).lift w1) (arg (e.enter d1) w1)) (span ((arg e d1).lift w1) (arg (e.enter d1) w1))) d2 ((g.lift d1).lift w1)
  refine part ((g.lift d1).lift w1) ((p.lift d1).lift w1) ?_
  intro d3 w3
  refine both ?_ ?_
  · exact inputName (span ((arg ((e.enter d1).enter w1) d3).lift w3) (arg (((e.enter d1).enter w1).enter d3) w3)) ((((p.lift d1).lift w1).lift d3).lift w3) ((((x.lift d1).lift w1).lift d3).lift w3)
  refine any guards2 ?_
  intro d4
  exact expr ((((p.lift d1).lift w1).lift d3).lift w3) (env ((((x.lift d1).lift w1).lift d3).lift w3) (((span ((arg e d1).lift w1) (arg (e.enter d1) w1)).lift d3).lift w3) (span ((arg ((e.enter d1).enter w1) d3).lift w3) (arg (((e.enter d1).enter w1).enter d3) w3))) d4 ((((g.lift d1).lift w1).lift d3).lift w3)

end Blocks.Parser.Scope
