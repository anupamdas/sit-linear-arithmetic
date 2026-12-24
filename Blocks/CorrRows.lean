import Blocks.CorrArrays

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}

theorem top {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁) :
    e.Num (Region.top r₀) (Region.top r₁) := by
  unfold Region.top
  exact add r.b r.m

theorem ell {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁) :
    e.Num (Region.ell r₀) (Region.ell r₁) := by
  unfold Region.ell
  exact len r.m

theorem base {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁) :
    e.Num (Region.base r₀) (Region.base r₁) := by
  unfold Region.base
  exact scale 32 r.b

theorem stop {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁) :
    e.Num (Region.stop r₀) (Region.stop r₁) := by
  unfold Region.stop
  exact scale 32 (top r)

theorem width {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁) :
    e.Num (Region.width r₀) (Region.width r₁) := by
  unfold Region.width
  exact offset (ell r) 3

theorem localWidth {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁) :
    e.Num (Region.localWidth r₀) (Region.localWidth r₁) := by
  unfold Region.localWidth
  exact succ (len (succ (scale 3 r.h)))

theorem shape {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁) :
    e.BoolQ (Region.shape r₀) (Region.shape r₁) := by
  unfold Region.shape
  refine both ?_ ?_
  · exact le (num e 3) r.m
  refine both ?_ ?_
  · refine either ?_ ?_
    · refine both ?_ ?_
      · exact eq r.h (one e)
      exact le (len (ell r)) (num e 6)
    refine both ?_ ?_
    · exact lt (one e) r.h
    exact eq (offset r.h 5) (len (ell r))
  refine both ?_ ?_
  · exact ceilMultiple r.data.p (width r) r.h r.group
  refine both ?_ ?_
  · refine up r.data.p r.m ?_
    intro d1
    refine both ?_ ?_
    · exact boundary (half (ell (r.lift d1))) (arg e d1)
    exact ceilMultiple (((r.lift d1).data).p) (succ (arg e d1)) ((r.lift d1).group) ((r.lift d1).page)
  exact tt e

theorem piece {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Region.piece r₀ i₀) (Region.piece r₁ i₁) := by
  unfold Region.piece
  refine both ?_ ?_
  · exact lt i r.m
  exact multiple r.data.p i r.h

theorem fill {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {u₀ : Term} {u₁ : D} (u : e.Num u₀ u₁) :
    e.BoolQ (Region.fill r₀ i₀ u₀) (Region.fill r₁ i₁ u₁) := by
  unfold Region.fill
  exact shorter (add i r.h) r.m (add i u)

theorem recent {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁)
    {d₀ : Term} {d₁ : D} (d : e.Num d₀ d₁) :
    e.BoolQ (Region.recent r₀ i₀ j₀ d₀) (Region.recent r₁ i₁ j₁ d₁) := by
  unfold Region.recent
  refine both ?_ ?_
  · exact digitRange d
  refine up r.data.p r.h ?_
  intro d1
  refine both ?_ ?_
  · exact fill (r.lift d1) (i.lift d1) (arg e d1)
  refine either ?_ ?_
  · refine both ?_ ?_
    · exact le (arg e d1) (j.lift d1)
    exact eq (d.lift d1) (zero (e.enter d1))
  refine inside (((r.lift d1).data).p) (arg e d1) ?_
  intro d2
  refine both ?_ ?_
  · exact eq (succ (add (arg (e.enter d1) d2) ((j.lift d1).lift d2))) ((arg e d1).lift d2)
  exact nibble ((((r.lift d1).lift d2).data).p) (add (((r.lift d1).lift d2).b) (add ((i.lift d1).lift d2) (arg (e.enter d1) d2))) ((d.lift d1).lift d2)

theorem keyAt {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {t₀ : Term} {t₁ : D} (t : e.Num t₀ t₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁)
    {x₀ : Term} {x₁ : D} (x : e.Num x₀ x₁) :
    e.BoolQ (Region.keyAt r₀ t₀ j₀ x₀) (Region.keyAt r₁ t₁ j₁ x₁) := by
  unfold Region.keyAt
  refine up r.data.p r.m ?_
  intro d1
  refine both ?_ ?_
  · exact boundary (j.lift d1) (arg e d1)
  exact read (((r.lift d1).data).p) (t.lift d1) (scale 6 (arg e d1)) (scale 6 (succ (arg e d1))) (x.lift d1)

theorem keyStep {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {t₀ : Term} {t₁ : D} (t : e.Num t₀ t₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁) :
    e.BoolQ (Region.keyStep r₀ i₀ t₀ j₀) (Region.keyStep r₁ i₁ t₁ j₁) := by
  unfold Region.keyStep
  refine up r.data.p r.m ?_
  intro d1
  refine up (((r.lift d1).data).p) (num (e.enter d1) 13) ?_
  intro d2
  refine both ?_ ?_
  · exact keyAt ((r.lift d1).lift d2) ((t.lift d1).lift d2) ((j.lift d1).lift d2) ((arg e d1).lift d2)
  refine both ?_ ?_
  · exact recent ((r.lift d1).lift d2) ((i.lift d1).lift d2) ((j.lift d1).lift d2) (arg (e.enter d1) d2)
  refine both ?_ ?_
  · exact keyAt ((r.lift d1).lift d2) ((t.lift d1).lift d2) (succ ((j.lift d1).lift d2)) (cantor ((arg e d1).lift d2) (offset (arg (e.enter d1) d2) 16))
  exact tt ((e.enter d1).enter d2)

theorem key {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {k₀ : Term} {k₁ : D} (k : e.Num k₀ k₁) :
    e.BoolQ (Region.key r₀ i₀ k₀) (Region.key r₁ i₁ k₁) := by
  unfold Region.key
  refine someBit r.data.p ?_
  intro d1
  refine both ?_ ?_
  · exact le (len (arg e d1)) (ell (r.lift d1))
  refine both ?_ ?_
  · exact keyAt (r.lift d1) (arg e d1) (zero (e.enter d1)) (zero (e.enter d1))
  refine both ?_ ?_
  · refine before (((r.lift d1).data).p) ((r.lift d1).h) ?_
    intro d2
    exact keyStep ((r.lift d1).lift d2) ((i.lift d1).lift d2) ((arg e d1).lift d2) (arg (e.enter d1) d2)
  refine both ?_ ?_
  · exact keyAt (r.lift d1) (arg e d1) ((r.lift d1).h) (k.lift d1)
  exact tt (e.enter d1)

theorem address {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {k₀ : Term} {k₁ : D} (k : e.Num k₀ k₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁) :
    e.Num (Region.address r₀ k₀ j₀) (Region.address r₁ k₁ j₁) := by
  unfold Region.address
  exact add (base r) (mul (localWidth r) (cantor k j))

theorem dictionary {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {k₀ : Term} {k₁ : D} (k : e.Num k₀ k₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁)
    {value₀ : Term} {value₁ : D} (value : e.Num value₀ value₁) :
    e.BoolQ (Region.dictionary r₀ c k₀ j₀ value₀) (Region.dictionary r₁ c k₁ j₁ value₁) := by
  unfold Region.dictionary
  exact read r.data.p (table r.data c) (address r k j) (localWidth r) value

theorem rowStep {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {k₀ : Term} {k₁ : D} (k : e.Num k₀ k₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁) :
    e.BoolQ (Region.rowStep r₀ c i₀ k₀ j₀) (Region.rowStep r₁ c i₁ k₁ j₁) := by
  unfold Region.rowStep
  refine up r.data.p (num e 13) ?_
  intro d1
  refine up (((r.lift d1).data).p) (j.lift d1) ?_
  intro d2
  refine up ((((r.lift d1).lift d2).data).p) (succ ((j.lift d1).lift d2)) ?_
  intro d3
  refine both ?_ ?_
  · exact recent (((r.lift d1).lift d2).lift d3) (((i.lift d1).lift d2).lift d3) (((j.lift d1).lift d2).lift d3) (((arg e d1).lift d2).lift d3)
  refine both ?_ ?_
  · exact dictionary (((r.lift d1).lift d2).lift d3) c (((k.lift d1).lift d2).lift d3) (((j.lift d1).lift d2).lift d3) ((arg (e.enter d1) d2).lift d3)
  refine both ?_ ?_
  · exact dictionary (((r.lift d1).lift d2).lift d3) c (((k.lift d1).lift d2).lift d3) (succ (((j.lift d1).lift d2).lift d3)) (arg ((e.enter d1).enter d2) d3)
  refine both ?_ ?_
  · exact increment c (((arg e d1).lift d2).lift d3) ((arg (e.enter d1) d2).lift d3) (arg ((e.enter d1).enter d2) d3)
  exact tt (((e.enter d1).enter d2).enter d3)

theorem row {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁) :
    e.BoolQ (Region.row r₀ c i₀) (Region.row r₁ c i₁) := by
  unfold Region.row
  refine up r.data.p r.m ?_
  intro d1
  refine both ?_ ?_
  · exact key (r.lift d1) (i.lift d1) (arg e d1)
  refine both ?_ ?_
  · exact le (add (address (r.lift d1) (arg e d1) ((r.lift d1).h)) (localWidth (r.lift d1))) (add (base (r.lift d1)) ((r.lift d1).m))
  refine both ?_ ?_
  · exact dictionary (r.lift d1) c (arg e d1) (zero (e.enter d1)) (zero (e.enter d1))
  refine both ?_ ?_
  · refine before (((r.lift d1).data).p) ((r.lift d1).h) ?_
    intro d2
    exact rowStep ((r.lift d1).lift d2) c ((i.lift d1).lift d2) ((arg e d1).lift d2) (arg (e.enter d1) d2)
  exact tt (e.enter d1)

theorem uses {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {k₀ : Term} {k₁ : D} (k : e.Num k₀ k₁)
    {j₀ : Term} {j₁ : D} (j : e.Num j₀ j₁)
    {b₀ : Term} {b₁ : D} (b : e.Num b₀ b₁) :
    e.BoolQ (Region.uses r₀ k₀ j₀ b₀) (Region.uses r₁ k₁ j₁ b₁) := by
  unfold Region.uses
  refine both ?_ ?_
  · exact le (address r k j) b
  exact lt b (add (address r k j) (localWidth r))

theorem inRow {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {b₀ : Term} {b₁ : D} (b : e.Num b₀ b₁) :
    e.BoolQ (Region.inRow r₀ b₀) (Region.inRow r₁ b₁) := by
  unfold Region.inRow
  refine inside r.data.p r.m ?_
  intro d1
  refine up (((r.lift d1).data).p) ((r.lift d1).m) ?_
  intro d2
  refine both ?_ ?_
  · exact piece ((r.lift d1).lift d2) ((arg e d1).lift d2)
  refine both ?_ ?_
  · exact key ((r.lift d1).lift d2) ((arg e d1).lift d2) (arg (e.enter d1) d2)
  refine both ?_ ?_
  · refine up ((((r.lift d1).lift d2).data).p) (((r.lift d1).lift d2).h) ?_
    intro d3
    exact uses (((r.lift d1).lift d2).lift d3) ((arg (e.enter d1) d2).lift d3) (arg ((e.enter d1).enter d2) d3) (((b.lift d1).lift d2).lift d3)
  exact tt ((e.enter d1).enter d2)

theorem cleanTape {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    {t₀ : Term} {t₁ : D} (t : e.Num t₀ t₁)
    {valid₀ : Term → Query} {valid₁ : D → Prop} (valid : e.Branch valid₀ valid₁) :
    e.BoolQ (Region.cleanTape r₀ t₀ valid₀) (Region.cleanTape r₁ t₁ valid₁) := by
  unfold Region.cleanTape
  refine allBits t ?_
  intro d1
  refine imp ?_ ?_
  · refine both ?_ ?_
    · exact le (base (r.lift d1)) (arg e d1)
    refine both ?_ ?_
    · exact lt (arg e d1) (stop (r.lift d1))
    refine both ?_ ?_
    · exact bit (t.lift d1) (arg e d1)
    exact tt (e.enter d1)
  exact valid d1

theorem tableOK {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel) :
    e.BoolQ (Region.tableOK r₀ c) (Region.tableOK r₁ c) := by
  unfold Region.tableOK
  refine both ?_ ?_
  · refine imp ?_ ?_
    · exact lt (one e) r.h
    refine before r.data.p r.m ?_
    intro d1
    refine imp ?_ ?_
    · exact piece (r.lift d1) (arg e d1)
    exact row (r.lift d1) c (arg e d1)
  refine cleanTape r (table r.data c) ?_
  intro d2
  refine both ?_ ?_
  · exact lt (one (e.enter d2)) ((r.lift d2).h)
  exact inRow (r.lift d2) (arg e d2)

theorem partialCount {r₀ : Region written} {r₁ : Region (model R)} (r : e.Area r₀ r₁)
    (c : Plain.Channel)
    {i₀ : Term} {i₁ : D} (i : e.Num i₀ i₁)
    {z₀ : Term} {z₁ : D} (z : e.Num z₀ z₁)
    {x₀ : Term} {x₁ : D} (x : e.Num x₀ x₁) :
    e.BoolQ (Region.partialCount r₀ c i₀ z₀ x₀) (Region.partialCount r₁ c i₁ z₁ x₁) := by
  unfold Region.partialCount
  refine either ?_ ?_
  · refine both ?_ ?_
    · exact eq r.h (one e)
    refine both ?_ ?_
    · exact eq z (one e)
    refine both ?_ ?_
    · refine up r.data.p (num e 13) ?_
      intro d1
      refine both ?_ ?_
      · exact nibble (((r.lift d1).data).p) (add ((r.lift d1).b) (i.lift d1)) (arg e d1)
      exact increment c (arg e d1) (zero (e.enter d1)) (x.lift d1)
    exact tt e
  refine both ?_ ?_
  · exact lt (one e) r.h
  refine up r.data.p r.m ?_
  intro d2
  refine up (((r.lift d2).data).p) ((r.lift d2).h) ?_
  intro d3
  refine up ((((r.lift d2).lift d3).data).p) (((r.lift d2).lift d3).h) ?_
  intro d4
  refine up (((((r.lift d2).lift d3).lift d4).data).p) ((((r.lift d2).lift d3).lift d4).h) ?_
  intro d5
  refine both ?_ ?_
  · exact key ((((r.lift d2).lift d3).lift d4).lift d5) ((((i.lift d2).lift d3).lift d4).lift d5) ((((arg e d2).lift d3).lift d4).lift d5)
  refine both ?_ ?_
  · exact fill ((((r.lift d2).lift d3).lift d4).lift d5) ((((i.lift d2).lift d3).lift d4).lift d5) (((arg (e.enter d2) d3).lift d4).lift d5)
  refine both ?_ ?_
  · exact eq (add ((((z.lift d2).lift d3).lift d4).lift d5) ((arg ((e.enter d2).enter d3) d4).lift d5)) (((arg (e.enter d2) d3).lift d4).lift d5)
  refine both ?_ ?_
  · exact dictionary ((((r.lift d2).lift d3).lift d4).lift d5) c ((((arg e d2).lift d3).lift d4).lift d5) ((arg ((e.enter d2).enter d3) d4).lift d5) (arg (((e.enter d2).enter d3).enter d4) d5)
  refine both ?_ ?_
  · exact dictionary ((((r.lift d2).lift d3).lift d4).lift d5) c ((((arg e d2).lift d3).lift d4).lift d5) (((arg (e.enter d2) d3).lift d4).lift d5) (add ((((x.lift d2).lift d3).lift d4).lift d5) (arg (((e.enter d2).enter d3).enter d4) d5))
  exact tt ((((e.enter d2).enter d3).enter d4).enter d5)

end Blocks.Parser.Scope
