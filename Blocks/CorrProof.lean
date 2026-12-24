import Blocks.CorrStates

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}

theorem kind {r₀ r₁ x₀ x₁} (r : e.Area r₀ r₁) (U : Theory)
    (x : e.Cut x₀ x₁) (k : ModelSchema.Kind) :
    e.BoolQ (r₀.kind U x₀ k) (r₁.kind U x₁ k) := by
  cases k with
  | form => exact form r x
  | matrix => exact matrix r U x
  | name => exact name x r.data.p

theorem EnvQ.extend {u v i j} (x : e.EnvQ u v) (k : e.Cut i j) :
    e.EnvQ (ModelSchema.extend u i) (ModelSchema.extend v j) := by
  rintro (_ | l)
  · exact k
  · exact x l

theorem run {r₀ r₁ u₀ u₁} (r : e.Area r₀ r₁) (U : Theory) (u : e.Cut u₀ u₁)
    (q : ModelSchema.Query) {x y} (ρ : e.EnvQ x y) :
    e.BoolQ (r₀.run U u₀ q x) (r₁.run U u₁ q y) := by
  induction q generalizing e x y with
  | bind k q ih =>
    rw [Region.run,Region.run]
    apply part u r.data.p
    intro i j
    have a := (r.lift i).lift j
    have b := span ((arg e i).lift j) (arg (e.enter i) j)
    exact both (kind a U b k) (ih a ((u.lift i).lift j) (((ρ.lift i).lift j).extend b))
  | either p q hp hq =>
    rw [Region.run,Region.run]
    exact either (hp r u ρ) (hq r u ρ)
  | both p q hp hq =>
    rw [Region.run,Region.run]
    exact both (hp r u ρ) (hq r u ρ)
  | different i j =>
    rw [Region.run,Region.run]
    exact neg (same (ρ i) r.data.p (ρ j))
  | matchWord a => exact expr r.data.p ρ a u
  | basic =>
    rw [Region.run,Region.run]
    exact any Blocks.base (fun a => literal u r.data.p (Words.word a))

theorem isAxiom {r₀ r₁ u₀ u₁} (r : e.Area r₀ r₁) (U : Theory) (u : e.Cut u₀ u₁) :
    e.BoolQ (r₀.isAxiom U u₀) (r₁.isAxiom U u₁) := by
  unfold Region.isAxiom
  exact run r U u (queries U) (fun _ => span u.start u.start)



theorem beginning {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Input.beginning x₀ i₀) (Input.beginning x₁ i₁) := by
  unfold Input.beginning
  refine either ?_ ?_
  · exact eq i (zero e)
  refine inside x.p i ?_
  intro d1
  refine both ?_ ?_
  · exact eq (succ (arg e d1)) (i.lift d1)
  exact token ((x.lift d1).p) (arg e d1) Words.Tok.sep

theorem line {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Input.line x₀ u₀) (Input.line x₁ u₁) := by
  unfold Input.line
  refine both ?_ ?_
  · exact nonempty u
  refine both ?_ ?_
  · exact beginning x u.start
  refine both ?_ ?_
  · exact token x.p u.stop Words.Tok.sep
  refine both ?_ ?_
  · refine window x.p u.start u.stop ?_
    intro d1
    refine neg ?_
    exact token ((x.lift d1).p) (arg e d1) Words.Tok.sep
  exact tt e

theorem marks {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Input.marks x₀ i₀) (Input.marks x₁ i₁) := by
  unfold Input.marks
  exact bit (mask x) i

theorem earlier {r₀ r₁ u v} (r : e.Area r₀ r₁) (i : e.Num u v)
    {f : Span written → Query} {g : Span (model R) → Prop}
    (h : ∀ x y, ((e.enter x).enter y).BoolQ
      (f ⟨.var (e.n+1),.var e.n⟩) (g ⟨y,x⟩)) :
    e.BoolQ (r₀.earlier u f) (r₁.earlier v g) := by
  unfold Region.earlier
  apply inside r.data.p i
  intro x
  apply inside (r.data.p.lift x) (arg e x)
  intro y
  have m := (r.lift x).lift y
  have a := arg (e.enter x) y
  have b := (arg e x).lift y
  apply both (line m.data (span a b))
  apply both (either (le m.b a) (marks m.data b))
  exact both (h x y) (tt _)



theorem mp {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.mp r₀ u₀) (Region.mp r₁ u₁) := by
  unfold Region.mp
  refine earlier r u.start ?_
  intro d1 w1
  refine earlier ((r.lift d1).lift w1) (((u.lift d1).lift w1).start) ?_
  intro d2 w2
  refine both ?_ ?_
  · exact first (span (arg (((e.enter d1).enter w1).enter d2) w2) ((arg ((e.enter d1).enter w1) d2).lift w2)) ((((((r.lift d1).lift w1).lift d2).lift w2).data).p) Words.Tok.imp
  refine split (tail (span (arg (((e.enter d1).enter w1).enter d2) w2) ((arg ((e.enter d1).enter w1) d2).lift w2))) ((((((r.lift d1).lift w1).lift d2).lift w2).data).p) ?_
  intro d3
  refine both ?_ ?_
  · exact same (span (((tail (span (arg (((e.enter d1).enter w1).enter d2) w2) ((arg ((e.enter d1).enter w1) d2).lift w2))).lift d3).start) (arg ((((e.enter d1).enter w1).enter d2).enter w2) d3)) (((((((r.lift d1).lift w1).lift d2).lift w2).lift d3).data).p) ((((span (arg (e.enter d1) w1) ((arg e d1).lift w1)).lift d2).lift w2).lift d3)
  exact same (span (arg ((((e.enter d1).enter w1).enter d2).enter w2) d3) (((tail (span (arg (((e.enter d1).enter w1).enter d2) w2) ((arg ((e.enter d1).enter w1) d2).lift w2))).lift d3).stop)) (((((((r.lift d1).lift w1).lift d2).lift w2).lift d3).data).p) (((((u.lift d1).lift w1).lift d2).lift w2).lift d3)

theorem gen {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.gen r₀ u₀) (Region.gen r₁ u₁) := by
  unfold Region.gen
  refine both ?_ ?_
  · exact first u r.data.p Words.Tok.all
  refine split (tail u) r.data.p ?_
  intro d1
  refine both ?_ ?_
  · exact name (span (((tail u).lift d1).start) (arg e d1)) (((r.lift d1).data).p)
  refine earlier (r.lift d1) ((u.lift d1).start) ?_
  intro d2 w2
  exact same (((span (arg e d1) (((tail u).lift d1).stop)).lift d2).lift w2) (((((r.lift d1).lift d2).lift w2).data).p) (span (arg ((e.enter d1).enter d2) w2) ((arg (e.enter d1) d2).lift w2))

theorem numbered {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁) :
    e.BoolQ (Region.numbered r₀ u₀ j₀) (Region.numbered r₁ u₁ j₁) := by
  unfold Region.numbered
  refine both ?_ ?_
  · exact line r.data u
  refine both ?_ ?_
  · exact count r Plain.Channel.line (succ u.stop) j
  refine both ?_ ?_
  · exact count r Plain.Channel.line u.start (succ j)
  exact tt e

theorem checked {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {u₀ : Span written} {u₁ : Span (model R)} (u : e.Cut u₀ u₁) :
    e.BoolQ (Region.checked r₀ U u₀) (Region.checked r₁ U u₁) := by
  unfold Region.checked
  refine both ?_ ?_
  · exact parsed r U u
  refine both ?_ ?_
  · exact blank r U u.stop
  refine both ?_ ?_
  · refine either ?_ ?_
    · exact isAxiom r U u
    refine either ?_ ?_
    · exact gen r u
    refine either ?_ ?_
    · exact mp r u
    exact ff e
  exact tt e

theorem atNumber {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁) :
    e.BoolQ (Region.atNumber r₀ U j₀) (Region.atNumber r₁ U j₁) := by
  unfold Region.atNumber
  refine between r.data.p r.b (top r) ?_
  intro d1
  refine inside (((r.lift d1).data).p) (top (r.lift d1)) ?_
  intro d2
  refine both ?_ ?_
  · exact numbered ((r.lift d1).lift d2) (span ((arg e d1).lift d2) (arg (e.enter d1) d2)) ((j.lift d1).lift d2)
  exact checked ((r.lift d1).lift d2) U (span ((arg e d1).lift d2) (arg (e.enter d1) d2))

theorem lines {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory) :
    e.BoolQ (Region.lines r₀ U) (Region.lines r₁ U) := by
  unfold Region.lines
  refine up r.data.p r.m ?_
  intro d1
  refine both ?_ ?_
  · exact lt (zero (e.enter d1)) (arg e d1)
  refine both ?_ ?_
  · exact count (r.lift d1) Plain.Channel.line ((r.lift d1).b) (arg e d1)
  refine both ?_ ?_
  · refine before (((r.lift d1).data).p) (arg e d1) ?_
    intro d2
    exact atNumber ((r.lift d1).lift d2) U (arg (e.enter d1) d2)
  exact tt (e.enter d1)

theorem ok {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (U : Theory) :
    e.BoolQ (Region.ok r₀ U) (Region.ok r₁ U) := by
  unfold Region.ok
  refine both ?_ ?_
  · exact shape r
  refine both ?_ ?_
  · refine every channels ?_
    intro d1
    exact counters r d1
  refine both ?_ ?_
  · exact lines r U
  exact tt e

theorem firstInBlock {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Input.firstInBlock x₀ i₀) (Input.firstInBlock x₁ i₁) := by
  unfold Input.firstInBlock
  refine either ?_ ?_
  · exact eq i (zero e)
  refine inside x.p i ?_
  intro d1
  refine both ?_ ?_
  · exact eq (succ (arg e d1)) (i.lift d1)
  exact marks (x.lift d1) (arg e d1)

theorem sizeLimits {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    (U : Theory)
    {n₀ : Term} {n₁ : D} (n : e.Num n₀ n₁) :
    e.BoolQ (Input.sizeLimits x₀ U n₀) (Input.sizeLimits x₁ U n₁) := by
  unfold Input.sizeLimits
  refine both ?_ ?_
  · exact le (len (mask x)) n
  refine both ?_ ?_
  · refine every channels ?_
    intro d1
    refine both ?_ ?_
    · exact le (len (table x d1)) (scale 32 n)
    refine both ?_ ?_
    · exact le (len (groups x d1)) (scale 32 n)
    refine both ?_ ?_
    · exact le (len (pages x d1)) (scale 32 n)
    exact tt e
  refine both ?_ ?_
  · refine every (List.range ((Theory.level U+1))) ?_
    intro d3
    refine every [Bool.true,Bool.false] ?_
    intro d4
    exact le (len (state x d4 d3)) n
  exact tt e

theorem ending {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    (U : Theory)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Input.ending x₀ U i₀) (Input.ending x₁ U i₁) := by
  unfold Input.ending
  refine up x.p i ?_
  intro d1
  refine up ((x.lift d1).p) (succ (i.lift d1)) ?_
  intro d2
  refine both ?_ ?_
  · exact token (((x.lift d1).lift d2).p) ((i.lift d1).lift d2) Words.Tok.sep
  refine both ?_ ?_
  · exact firstInBlock ((x.lift d1).lift d2) ((arg e d1).lift d2)
  refine both ?_ ?_
  · refine window (((x.lift d1).lift d2).p) ((arg e d1).lift d2) ((i.lift d1).lift d2) ?_
    intro d3
    refine neg ?_
    exact marks (((x.lift d1).lift d2).lift d3) (arg ((e.enter d1).enter d2) d3)
  refine both ?_ ?_
  · exact eq (add ((arg e d1).lift d2) (arg (e.enter d1) d2)) (succ ((i.lift d1).lift d2))
  refine both ?_ ?_
  · refine someBit (((x.lift d1).lift d2).p) ?_
    intro d4
    refine someBit ((((x.lift d1).lift d2).lift d4).p) ?_
    intro d5
    refine someBit (((((x.lift d1).lift d2).lift d4).lift d5).p) ?_
    intro d6
    exact ok (area (((((x.lift d1).lift d2).lift d4).lift d5).lift d6) (((((arg e d1).lift d2).lift d4).lift d5).lift d6) ((((arg (e.enter d1) d2).lift d4).lift d5).lift d6) (((arg ((e.enter d1).enter d2) d4).lift d5).lift d6) ((arg (((e.enter d1).enter d2).enter d4) d5).lift d6) (arg ((((e.enter d1).enter d2).enter d4).enter d5) d6)) U
  exact tt ((e.enter d1).enter d2)

theorem last {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    {n₀ : Term} {n₁ : D} (n : e.Num n₀ n₁) :
    e.BoolQ (Input.last x₀ n₀) (Input.last x₁ n₁) := by
  unfold Input.last
  refine inside x.p n ?_
  intro d1
  refine both ?_ ?_
  · exact eq (succ (arg e d1)) (n.lift d1)
  refine both ?_ ?_
  · exact marks (x.lift d1) (arg e d1)
  refine both ?_ ?_
  · refine inside ((x.lift d1).p) (arg e d1) ?_
    intro d2
    refine both ?_ ?_
    · exact line ((x.lift d1).lift d2) (span (arg (e.enter d1) d2) ((arg e d1).lift d2))
    exact spells (span (arg (e.enter d1) d2) ((arg e d1).lift d2)) (((x.lift d1).lift d2).p) (((x.lift d1).lift d2).a)
  exact tt (e.enter d1)

theorem scan {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    (U : Theory)
    {n₀ : Term} {n₁ : D} (n : e.Num n₀ n₁) :
    e.BoolQ (Input.scan x₀ U n₀) (Input.scan x₁ U n₁) := by
  unfold Input.scan
  refine before x.p n ?_
  intro d1
  refine both ?_ ?_
  · refine up ((x.lift d1).p) (num (e.enter d1) 13) ?_
    intro d2
    exact nibble (((x.lift d1).lift d2).p) ((arg e d1).lift d2) (arg (e.enter d1) d2)
  refine imp ?_ ?_
  · exact marks (x.lift d1) (arg e d1)
  exact ending (x.lift d1) U (arg e d1)

theorem proof {x₀ : Input written} {x₁ : Input (model R)} (x : e.Block x₀ x₁)
    (U : Theory) :
    e.BoolQ (Input.proof x₀ U) (Input.proof x₁ U) := by
  unfold Input.proof
  refine someBit x.p ?_
  intro d1
  refine both ?_ ?_
  · exact hasLength ((x.lift d1).p) (arg e d1)
  refine both ?_ ?_
  · exact le (num (e.enter d1) 3) (arg e d1)
  refine both ?_ ?_
  · exact sizeLimits (x.lift d1) U (arg e d1)
  refine both ?_ ?_
  · exact last (x.lift d1) (arg e d1)
  refine both ?_ ?_
  · exact scan (x.lift d1) U (arg e d1)
  exact tt (e.enter d1)

end Blocks.Parser.Scope
