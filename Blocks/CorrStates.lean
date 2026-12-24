import Blocks.CorrSpans

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}

theorem flag {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (p : Bool)
    (k : Nat)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Region.flag r₀ p k i₀) (Region.flag r₁ p k i₁) := by
  unfold Region.flag
  exact bit (state r.data p k) i

theorem flags {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {meaning₀ : Bool → Nat → Query} {meaning₁ : Bool → Nat → Prop} (meaning : e.Meanings meaning₀ meaning₁) :
    e.BoolQ (Region.flags r₀ U i₀ meaning₀) (Region.flags r₁ U i₁ meaning₁) := by
  unfold Region.flags
  refine every (List.range ((Theory.level U+1))) ?_
  intro d1
  refine every [Bool.true,Bool.false] ?_
  intro d2
  refine iff ?_ ?_
  · exact flag r d2 d1 i
  exact meaning d2 d1

theorem blank {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Region.blank r₀ U i₀) (Region.blank r₁ U i₁) := by
  unfold Region.blank
  refine flags r U i ?_
  intro d1 w1
  exact ff e

theorem arrowState {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {x₀ : Span written} {x₁ : Span (model R)} (x : e.Cut x₀ x₁)
    {y₀ : Span written} {y₁ : Span (model R)} (y : e.Cut y₀ y₁)
    (s : Bool)
    (k : Nat) :
    e.BoolQ (Region.arrowState r₀ x₀ y₀ s k) (Region.arrowState r₁ x₁ y₁ s k) := by
  unfold Region.arrowState
  refine both ?_ ?_
  · exact flag r (!s) k x.start
  exact flag r s k y.start

theorem binary {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.binary r₀ U u₀) (Region.binary r₁ U u₁) := by
  unfold Region.binary
  refine split (tail u) r.data.p ?_
  intro d1
  refine both ?_ ?_
  · exact form (r.lift d1) (span (((tail u).lift d1).start) (arg e d1))
  refine both ?_ ?_
  · exact form (r.lift d1) (span (arg e d1) (((tail u).lift d1).stop))
  refine both ?_ ?_
  · refine either ?_ ?_
    · refine both ?_ ?_
      · exact first (u.lift d1) (((r.lift d1).data).p) Words.Tok.imp
      refine flags (r.lift d1) U ((u.lift d1).start) ?_
      intro d2 w2
      exact arrowState (r.lift d1) (span (((tail u).lift d1).start) (arg e d1)) (span (arg e d1) (((tail u).lift d1).stop)) d2 w2
    refine both ?_ ?_
    · exact first (u.lift d1) (((r.lift d1).data).p) Words.Tok.iff
    refine flags (r.lift d1) U ((u.lift d1).start) ?_
    intro d3 w3
    refine both ?_ ?_
    · exact arrowState (r.lift d1) (span (((tail u).lift d1).start) (arg e d1)) (span (arg e d1) (((tail u).lift d1).stop)) d3 w3
    exact arrowState (r.lift d1) (span (arg e d1) (((tail u).lift d1).stop)) (span (((tail u).lift d1).start) (arg e d1)) d3 w3
  exact tt (e.enter d1)

theorem bindState {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {x₀ : Span written} {x₁ : Span (model R)} (x : e.Cut x₀ x₁)
    {b₀ : Span written} {b₁ : Span (model R)} (b : e.Cut b₀ b₁)
    (s : Bool)
    (k : Nat) :
    e.BoolQ (Region.bindState r₀ x₀ b₀ s k) (Region.bindState r₁ x₁ b₁ s k) := by
  unfold Region.bindState
  refine both ?_ ?_
  · exact first b r.data.p Words.Tok.imp
  refine split (tail b) r.data.p ?_
  intro d1
  refine both ?_ ?_
  · exact form (r.lift d1) (span (((tail b).lift d1).start) (arg e d1))
  refine both ?_ ?_
  · exact form (r.lift d1) (span (arg e d1) (((tail b).lift d1).stop))
  refine both ?_ ?_
  · exact guard (span (((tail b).lift d1).start) (arg e d1)) (((r.lift d1).data).p) (x.lift d1)
  refine both ?_ ?_
  · exact flag (r.lift d1) s k ((span (arg e d1) (((tail b).lift d1).stop)).start)
  exact tt (e.enter d1)

theorem quantifier {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.quantifier r₀ U u₀) (Region.quantifier r₁ U u₁) := by
  unfold Region.quantifier
  refine both ?_ ?_
  · exact first u r.data.p Words.Tok.all
  refine split (tail u) r.data.p ?_
  intro d1
  refine both ?_ ?_
  · exact name (span (((tail u).lift d1).start) (arg e d1)) (((r.lift d1).data).p)
  refine both ?_ ?_
  · exact form (r.lift d1) (span (arg e d1) (((tail u).lift d1).stop))
  refine both ?_ ?_
  · refine flags (r.lift d1) U ((u.lift d1).start) ?_
    intro d2 w2
    exact bindState (r.lift d1) (span (((tail u).lift d1).start) (arg e d1)) (span (arg e d1) (((tail u).lift d1).stop)) d2 w2
  exact tt (e.enter d1)

theorem boundState {r₀ r₁ x₀ x₁ y₀ y₁ d₀ d₁} (r : e.Area r₀ r₁)
    (x : e.Cut x₀ x₁) (y : e.Cut y₀ y₁) (d : e.Cut d₀ d₁) (s : Bool) (k : Nat) :
    e.BoolQ (r₀.boundState x₀ y₀ d₀ s k) (r₁.boundState x₁ y₁ d₁ s k) := by
  unfold Region.boundState
  by_cases h : (if s then k-1 else k) = 0
  · simp only [h,if_true]
    exact ff e
  · simp only [h,if_false]
    exact both (neg (eqSize x y)) (flag r false _ d.start)



theorem bounded {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.bounded r₀ U u₀) (Region.bounded r₁ U u₁) := by
  unfold Region.bounded
  refine both ?_ ?_
  · exact first u r.data.p Words.Tok.bd
  refine split (tail u) r.data.p ?_
  intro d1
  refine split (span (arg e d1) (((tail u).lift d1).stop)) (((r.lift d1).data).p) ?_
  intro d2
  refine both ?_ ?_
  · exact name ((span (((tail u).lift d1).start) (arg e d1)).lift d2) ((((r.lift d1).lift d2).data).p)
  refine both ?_ ?_
  · exact name (span (((span (arg e d1) (((tail u).lift d1).stop)).lift d2).start) (arg (e.enter d1) d2)) ((((r.lift d1).lift d2).data).p)
  refine both ?_ ?_
  · exact form ((r.lift d1).lift d2) (span (arg (e.enter d1) d2) (((span (arg e d1) (((tail u).lift d1).stop)).lift d2).stop))
  refine both ?_ ?_
  · refine flags ((r.lift d1).lift d2) U (((u.lift d1).lift d2).start) ?_
    intro d3 w3
    exact boundState ((r.lift d1).lift d2) ((span (((tail u).lift d1).start) (arg e d1)).lift d2) (span (((span (arg e d1) (((tail u).lift d1).stop)).lift d2).start) (arg (e.enter d1) d2)) (span (arg (e.enter d1) d2) (((span (arg e d1) (((tail u).lift d1).stop)).lift d2).stop)) d3 w3
  exact tt ((e.enter d1).enter d2)

theorem atom {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.atom r₀ U u₀) (Region.atom r₁ U u₁) := by
  unfold Region.atom
  refine both ?_ ?_
  · refine flags r U u.start ?_
    intro d1 w1
    exact tt e
  refine either ?_ ?_
  · refine both ?_ ?_
    · exact first u r.data.p Words.Tok.zero
    exact name (tail u) r.data.p
  refine either ?_ ?_
  · refine both ?_ ?_
    · refine any [Words.Tok.eq,Words.Tok.succ,Words.Tok.le] ?_
      intro d2
      exact first u r.data.p d2
    refine split (tail u) r.data.p ?_
    intro d3
    refine both ?_ ?_
    · exact name (span (((tail u).lift d3).start) (arg e d3)) (((r.lift d3).data).p)
    exact name (span (arg e d3) (((tail u).lift d3).stop)) (((r.lift d3).data).p)
  refine either ?_ ?_
  · refine both ?_ ?_
    · refine any [Words.Tok.add,Words.Tok.mul] ?_
      intro d4
      exact first u r.data.p d4
    refine split (tail u) r.data.p ?_
    intro d5
    refine split (span (arg e d5) (((tail u).lift d5).stop)) (((r.lift d5).data).p) ?_
    intro d6
    refine both ?_ ?_
    · exact name ((span (((tail u).lift d5).start) (arg e d5)).lift d6) ((((r.lift d5).lift d6).data).p)
    refine both ?_ ?_
    · exact name (span (((span (arg e d5) (((tail u).lift d5).stop)).lift d6).start) (arg (e.enter d5) d6)) ((((r.lift d5).lift d6).data).p)
    refine both ?_ ?_
    · exact name (span (arg (e.enter d5) d6) (((span (arg e d5) (((tail u).lift d5).stop)).lift d6).stop)) ((((r.lift d5).lift d6).data).p)
    exact tt ((e.enter d5).enter d6)
  exact ff e

theorem negative {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.negative r₀ U u₀) (Region.negative r₁ U u₁) := by
  unfold Region.negative
  refine both ?_ ?_
  · exact first u r.data.p Words.Tok.neg
  refine both ?_ ?_
  · exact form r (tail u)
  refine both ?_ ?_
  · refine flags r U u.start ?_
    intro d1 w1
    exact flag r (!d1) w1 ((tail u).start)
  exact tt e

theorem typed {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.typed r₀ U u₀) (Region.typed r₁ U u₁) := by
  unfold Region.typed
  refine either ?_ ?_
  · exact atom r U u
  refine either ?_ ?_
  · exact negative r U u
  refine either ?_ ?_
  · exact binary r U u
  refine either ?_ ?_
  · exact quantifier r U u
  refine either ?_ ?_
  · exact bounded r U u
  exact ff e

theorem node {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {stop₀ : Term} {stop₁ : D} (stop : e.Num stop₀ stop₁) :
    e.BoolQ (Region.node r₀ U i₀ stop₀) (Region.node r₁ U i₁ stop₁) := by
  unfold Region.node
  refine both ?_ ?_
  · refine imp ?_ ?_
    · exact head (span i stop) r.data.p
    refine between r.data.p i stop ?_
    intro d1
    refine both ?_ ?_
    · exact form (r.lift d1) (span (i.lift d1) (arg e d1))
    exact typed (r.lift d1) U (span (i.lift d1) (arg e d1))
  refine imp ?_ ?_
  · refine neg ?_
    exact head (span i stop) r.data.p
  exact blank r U i

theorem parsed {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.parsed r₀ U u₀) (Region.parsed r₁ U u₁) := by
  unfold Region.parsed
  refine both ?_ ?_
  · exact form r u
  refine window r.data.p u.start u.stop ?_
  intro d1
  exact node (r.lift d1) U (arg e d1) ((u.lift d1).stop)

theorem matrix {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.matrix r₀ U u₀) (Region.matrix r₁ U u₁) := by
  unfold Region.matrix
  refine both ?_ ?_
  · exact form r u
  refine both ?_ ?_
  · exact flag r Bool.true (Theory.level U) u.start
  refine both ?_ ?_
  · exact distinctBounds u r.data.p
  refine both ?_ ?_
  · exact noOne u r.data.p
  exact tt e

end Blocks.Parser.Scope
