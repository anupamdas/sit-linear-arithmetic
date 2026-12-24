import Blocks.CorrRows

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}

theorem tupleBit {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {t₀ : Nat → Term} {t₁ : Nat → D} (t : e.VectorQ t₀ t₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Region.tupleBit r₀ t₀ i₀) (Region.tupleBit r₁ t₁ i₁) := by
  unfold Region.tupleBit
  refine any (List.range 32) ?_
  intro d1
  refine inside r.data.p (ell r) ?_
  intro d2
  refine both ?_ ?_
  · exact eq (i.lift d2) (add (scale d1 (ell (r.lift d2))) (arg e d2))
  exact bit (t.lift d2 d1) (arg e d2)

theorem atTotal {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {t₀ : Nat → Term} {t₁ : Nat → D} (t : e.VectorQ t₀ t₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.atTotal r₀ t₀ j₀ v₀) (Region.atTotal r₁ t₁ j₁ v₁) := by
  unfold Region.atTotal
  refine both ?_ ?_
  · exact le (add (mul j (len r.group)) (len r.group)) (scale 32 (ell r))
  refine both ?_ ?_
  · exact le (len v) (len r.group)
  refine both ?_ ?_
  · refine before r.data.p (len r.group) ?_
    intro d1
    refine iff ?_ ?_
    · exact tupleBit (r.lift d1) (t.lift d1) (add ((mul j (len r.group)).lift d1) (arg e d1))
    exact bit (v.lift d1) (arg e d1)
  exact tt e

theorem previous {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {t₀ : Nat → Term} {t₁ : Nat → D} (t : e.VectorQ t₀ t₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.previous r₀ t₀ j₀ v₀) (Region.previous r₁ t₁ j₁ v₁) := by
  unfold Region.previous
  refine either ?_ ?_
  · refine both ?_ ?_
    · exact eq j (zero e)
    exact eq v (zero e)
  refine inside r.data.p j ?_
  intro d1
  refine both ?_ ?_
  · exact eq (succ (arg e d1)) (j.lift d1)
  exact atTotal (r.lift d1) (t.lift d1) (arg e d1) (v.lift d1)

theorem running {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {t₀ : Nat → Term} {t₁ : Nat → D} (t : e.VectorQ t₀ t₁)
    {start₀ : Term} {start₁ : D} (start : e.Num start₀ start₁)
    {stop₀ : Term} {stop₁ : D} (stop : e.Num stop₀ stop₁)
    {answer₀ : Term} {answer₁ : D} (answer : e.Num answer₀ answer₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁) :
    e.BoolQ (Region.running r₀ c t₀ start₀ stop₀ answer₀ j₀) (Region.running r₁ c t₁ start₁ stop₁ answer₁ j₁) := by
  unfold Region.running
  refine imp ?_ ?_
  · exact lt (add start (mul j r.h)) stop
  refine up r.data.p r.h ?_
  intro d1
  refine up (((r.lift d1).data).p) ((r.lift d1).h) ?_
  intro d2
  refine up ((((r.lift d1).lift d2).data).p) (((r.lift d1).lift d2).group) ?_
  intro d3
  refine both ?_ ?_
  · exact shorter (add ((((add start (mul j r.h)).lift d1).lift d2).lift d3) ((((r.lift d1).lift d2).lift d3).h)) (((stop.lift d1).lift d2).lift d3) (add ((((add start (mul j r.h)).lift d1).lift d2).lift d3) (((arg e d1).lift d2).lift d3))
  refine both ?_ ?_
  · exact partialCount (((r.lift d1).lift d2).lift d3) c ((((add start (mul j r.h)).lift d1).lift d2).lift d3) (((arg e d1).lift d2).lift d3) ((arg (e.enter d1) d2).lift d3)
  refine both ?_ ?_
  · exact previous (((r.lift d1).lift d2).lift d3) (((t.lift d1).lift d2).lift d3) (((j.lift d1).lift d2).lift d3) (arg ((e.enter d1).enter d2) d3)
  refine both ?_ ?_
  · exact atTotal (((r.lift d1).lift d2).lift d3) (((t.lift d1).lift d2).lift d3) (((j.lift d1).lift d2).lift d3) (add (arg ((e.enter d1).enter d2) d3) ((arg (e.enter d1) d2).lift d3))
  refine both ?_ ?_
  · refine imp ?_ ?_
    · exact le (((stop.lift d1).lift d2).lift d3) (add ((((add start (mul j r.h)).lift d1).lift d2).lift d3) ((((r.lift d1).lift d2).lift d3).h))
    exact eq (((answer.lift d1).lift d2).lift d3) (add (arg ((e.enter d1).enter d2) d3) ((arg (e.enter d1) d2).lift d3))
  exact tt (((e.enter d1).enter d2).enter d3)

theorem chunks {r₀ r₁} (r : e.Area r₀ r₁) (c : Plain.Channel)
    {s s' t t' v v'} (a : e.Num s s') (b : e.Num t t') (z : e.Num v v')
    (n : Nat) {u w} (x : e.VectorQ u w) :
    e.BoolQ (r₀.chunks n u fun f => written.before r₀.p r₀.group (r₀.running c f s t v))
      (r₁.chunks n w fun f => (model R).before r₁.p r₁.group (r₁.running c f s' t' v')) := by
  induction n generalizing e u w with
  | zero =>
    rw [Region.chunks,Region.chunks]
    apply before r.data.p r.group
    intro i
    exact running (r.lift i) c (x.lift i) (a.lift i) (b.lift i) (z.lift i) (arg e i)
  | succ n ih =>
    rw [Region.chunks,Region.chunks]
    apply someBit r.data.p
    intro i
    apply both (le (len (arg e i)) (ell (r.lift i)))
    exact ih (r.lift i) (a.lift i) (b.lift i) (z.lift i) ((x.lift i).pushV (arg e i))

theorem groupPrefix {r₀ r₁} (r : e.Area r₀ r₁) (c : Plain.Channel)
    {s s' t t' v v'} (a : e.Num s s') (b : e.Num t t') (z : e.Num v v') :
    e.BoolQ (r₀.groupPrefix c s t v) (r₁.groupPrefix c s' t' v') := by
  unfold Region.groupPrefix
  apply both (le a b)
  apply both (le b r.m)
  apply both (le b (add a r.group))
  apply both (le z r.m)
  apply both (imp (eq a b) (eq z (zero _)))
  apply both _ (tt e)
  exact chunks r c a b z 32 (fun _ => zero _)



theorem place {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.Num (Region.place r₀ i₀) (Region.place r₁ i₁) := by
  unfold Region.place
  exact add (base r) (scale 8 i)

theorem cell {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {t₀ : Term} {t₁ : D} (t : e.Num t₀ t₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.cell r₀ t₀ i₀ v₀) (Region.cell r₁ t₁ i₁ v₁) := by
  unfold Region.cell
  refine both ?_ ?_
  · exact le v r.m
  exact read r.data.p t (place r i) (width r) v

theorem nextPage {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.nextPage r₀ c i₀ v₀) (Region.nextPage r₁ c i₁ v₁) := by
  unfold Region.nextPage
  refine both ?_ ?_
  · refine imp ?_ ?_
    · exact le r.m (add i r.page)
    exact eq v (zero e)
  refine imp ?_ ?_
  · exact lt (add i r.page) r.m
  exact cell r (pages r.data c) (add i r.page) v

theorem nextGroup {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.nextGroup r₀ c i₀ v₀) (Region.nextGroup r₁ c i₁ v₁) := by
  unfold Region.nextGroup
  refine both ?_ ?_
  · refine imp ?_ ?_
    · exact either (le r.m (add i r.group)) (multiple r.data.p (add i r.group) r.page)
    exact eq v (zero e)
  refine imp ?_ ?_
  · refine neg ?_
    exact either (le r.m (add i r.group)) (multiple r.data.p (add i r.group) r.page)
  exact cell r (groups r.data c) (add i r.group) v

theorem groupOK {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Region.groupOK r₀ c i₀) (Region.groupOK r₁ c i₁) := by
  unfold Region.groupOK
  refine up r.data.p r.m ?_
  intro d1
  refine up (((r.lift d1).data).p) ((r.lift d1).m) ?_
  intro d2
  refine up ((((r.lift d1).lift d2).data).p) (((r.lift d1).lift d2).m) ?_
  intro d3
  refine both ?_ ?_
  · exact shorter (add (((i.lift d1).lift d2).lift d3) ((((r.lift d1).lift d2).lift d3).group)) ((((r.lift d1).lift d2).lift d3).m) (((arg e d1).lift d2).lift d3)
  refine both ?_ ?_
  · exact groupPrefix (((r.lift d1).lift d2).lift d3) c (((i.lift d1).lift d2).lift d3) (((arg e d1).lift d2).lift d3) ((arg (e.enter d1) d2).lift d3)
  refine both ?_ ?_
  · exact nextGroup (((r.lift d1).lift d2).lift d3) c (((i.lift d1).lift d2).lift d3) (arg ((e.enter d1).enter d2) d3)
  refine both ?_ ?_
  · exact cell (((r.lift d1).lift d2).lift d3) (groups ((((r.lift d1).lift d2).lift d3).data) c) (((i.lift d1).lift d2).lift d3) (add ((arg (e.enter d1) d2).lift d3) (arg ((e.enter d1).enter d2) d3))
  exact tt (((e.enter d1).enter d2).enter d3)

theorem pageOK {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Region.pageOK r₀ c i₀) (Region.pageOK r₁ c i₁) := by
  unfold Region.pageOK
  refine up r.data.p r.m ?_
  intro d1
  refine up (((r.lift d1).data).p) ((r.lift d1).m) ?_
  intro d2
  refine both ?_ ?_
  · exact cell ((r.lift d1).lift d2) (groups (((r.lift d1).lift d2).data) c) ((i.lift d1).lift d2) ((arg e d1).lift d2)
  refine both ?_ ?_
  · exact nextPage ((r.lift d1).lift d2) c ((i.lift d1).lift d2) (arg (e.enter d1) d2)
  refine both ?_ ?_
  · exact cell ((r.lift d1).lift d2) (pages (((r.lift d1).lift d2).data) c) ((i.lift d1).lift d2) (add ((arg e d1).lift d2) (arg (e.enter d1) d2))
  exact tt ((e.enter d1).enter d2)

theorem levelOK {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {t₀ : Term} {t₁ : D} (t : e.Num t₀ t₁)
    {d₀ : Term} {d₁ : D} (d : e.Num d₀ d₁)
    {test₀ : Term → Query} {test₁ : D → Prop} (test : e.Branch test₀ test₁) :
    e.BoolQ (Region.levelOK r₀ t₀ d₀ test₀) (Region.levelOK r₁ t₁ d₁ test₁) := by
  unfold Region.levelOK
  refine both ?_ ?_
  · refine before r.data.p r.m ?_
    intro d1
    refine imp ?_ ?_
    · exact multiple (((r.lift d1).data).p) (arg e d1) (d.lift d1)
    refine both ?_ ?_
    · exact le (add (place (r.lift d1) (arg e d1)) (width (r.lift d1))) (add (base (r.lift d1)) (scale 16 ((r.lift d1).m)))
    exact test d1
  refine cleanTape r t ?_
  intro d2
  refine inside (((r.lift d2).data).p) ((r.lift d2).m) ?_
  intro d3
  refine both ?_ ?_
  · exact multiple ((((r.lift d2).lift d3).data).p) (arg (e.enter d2) d3) ((d.lift d2).lift d3)
  refine both ?_ ?_
  · exact le (place ((r.lift d2).lift d3) (arg (e.enter d2) d3)) ((arg e d2).lift d3)
  refine both ?_ ?_
  · exact lt ((arg e d2).lift d3) (add (place ((r.lift d2).lift d3) (arg (e.enter d2) d3)) (width ((r.lift d2).lift d3)))
  exact tt ((e.enter d2).enter d3)

theorem counters {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel) :
    e.BoolQ (Region.counters r₀ c) (Region.counters r₁ c) := by
  unfold Region.counters
  refine both ?_ ?_
  · exact tableOK r c
  refine both ?_ ?_
  · refine levelOK r (groups r.data c) r.group ?_
    intro d1
    exact groupOK (r.lift d1) c (arg e d1)
  refine both ?_ ?_
  · refine levelOK r (pages r.data c) r.page ?_
    intro d2
    exact pageOK (r.lift d2) c (arg e d2)
  exact tt e

theorem counter {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.counter r₀ c i₀ v₀) (Region.counter r₁ c i₁ v₁) := by
  unfold Region.counter
  refine either ?_ ?_
  · refine both ?_ ?_
    · exact eq i r.m
    exact eq v (zero e)
  refine both ?_ ?_
  · exact lt i r.m
  refine up r.data.p i ?_
  intro d1
  refine up (((r.lift d1).data).p) (i.lift d1) ?_
  intro d2
  refine up ((((r.lift d1).lift d2).data).p) (((r.lift d1).lift d2).m) ?_
  intro d3
  refine up (((((r.lift d1).lift d2).lift d3).data).p) ((((r.lift d1).lift d2).lift d3).m) ?_
  intro d4
  refine up ((((((r.lift d1).lift d2).lift d3).lift d4).data).p) (((((r.lift d1).lift d2).lift d3).lift d4).m) ?_
  intro d5
  refine both ?_ ?_
  · exact gridPoint (((((((r.lift d1).lift d2).lift d3).lift d4).lift d5).data).p) (((((i.lift d1).lift d2).lift d3).lift d4).lift d5) ((((((r.lift d1).lift d2).lift d3).lift d4).lift d5).group) (((((arg e d1).lift d2).lift d3).lift d4).lift d5)
  refine both ?_ ?_
  · exact gridPoint (((((((r.lift d1).lift d2).lift d3).lift d4).lift d5).data).p) (((((i.lift d1).lift d2).lift d3).lift d4).lift d5) ((((((r.lift d1).lift d2).lift d3).lift d4).lift d5).page) ((((arg (e.enter d1) d2).lift d3).lift d4).lift d5)
  refine both ?_ ?_
  · exact cell (((((r.lift d1).lift d2).lift d3).lift d4).lift d5) (groups ((((((r.lift d1).lift d2).lift d3).lift d4).lift d5).data) c) (((((arg e d1).lift d2).lift d3).lift d4).lift d5) (((arg ((e.enter d1).enter d2) d3).lift d4).lift d5)
  refine both ?_ ?_
  · exact nextPage (((((r.lift d1).lift d2).lift d3).lift d4).lift d5) c ((((arg (e.enter d1) d2).lift d3).lift d4).lift d5) ((arg (((e.enter d1).enter d2).enter d3) d4).lift d5)
  refine both ?_ ?_
  · exact groupPrefix (((((r.lift d1).lift d2).lift d3).lift d4).lift d5) c (((((arg e d1).lift d2).lift d3).lift d4).lift d5) (((((i.lift d1).lift d2).lift d3).lift d4).lift d5) (arg ((((e.enter d1).enter d2).enter d3).enter d4) d5)
  refine both ?_ ?_
  · exact eq (add (((((v.lift d1).lift d2).lift d3).lift d4).lift d5) (arg ((((e.enter d1).enter d2).enter d3).enter d4) d5)) (add (((arg ((e.enter d1).enter d2) d3).lift d4).lift d5) ((arg (((e.enter d1).enter d2).enter d3) d4).lift d5))
  exact tt (((((e.enter d1).enter d2).enter d3).enter d4).enter d5)

theorem count {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {cut₀ : Term} {cut₁ : D} (cut : e.Num cut₀ cut₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.count r₀ c cut₀ v₀) (Region.count r₁ c cut₁ v₁) := by
  unfold Region.count
  refine up r.data.p r.m ?_
  intro d1
  refine both ?_ ?_
  · exact eq (add ((r.lift d1).b) (arg e d1)) (cut.lift d1)
  exact counter (r.lift d1) c (arg e d1) (v.lift d1)

theorem diff {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {a₀ : Term} {a₁ : D} (a : e.Num a₀ a₁)
    {b₀ : Term} {b₁ : D} (b : e.Num b₀ b₁)
    {v₀ : Term} {v₁ : D} (v : e.Num v₀ v₁) :
    e.BoolQ (Region.diff r₀ c a₀ b₀ v₀) (Region.diff r₁ c a₁ b₁ v₁) := by
  unfold Region.diff
  refine up r.data.p r.m ?_
  intro d1
  refine both ?_ ?_
  · exact count (r.lift d1) c (b.lift d1) (arg e d1)
  exact count (r.lift d1) c (a.lift d1) (add (v.lift d1) (arg e d1))

end Blocks.Parser.Scope
