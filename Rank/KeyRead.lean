import Rank.KeyScan

/-!
# Reading and extending a key without disturbing its earlier fields
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {t i k u j x y v : m.X}


theorem Setup.depth (s : Setup r) (q : 1 < r.h) (a : j ≤ r.h)
    (e : m.lang.boundary j v) :
    v ≤ r.m ∧ 6*(v+1) ≤ m.R.len r.p := by
  have t := s.trace_field q a e
  exact ⟨by counting [Setup.em r,nn v],by counting [Setup.em r,s.mroom,nn v]⟩

theorem Setup.at_key (s : Setup r) (q : 1 < r.h) (a : j ≤ r.h)
    (e : m.lang.boundary j v) :
    r.keyAt t j x ↔ Slice t (6*v) (6*(v+1)) x := by
  read_terms [Region.keyAt,up s.mroom]
  obtain ⟨b,c⟩ := s.depth q a e
  constructor
  · rintro ⟨w,_,h,g⟩
    have d := edge_unique h e
    subst w
    exact (read_iff c).mp g
  · exact fun h => ⟨v,b,e,(read_iff c).mpr h⟩

theorem Setup.keyAt_unique (s : Setup r) (q : 1 < r.h) (a : j ≤ r.h)
    (g : r.keyAt t j x) (h : r.keyAt t j y) : x = y := by
  obtain ⟨v,e⟩ := edge_exists (s.small_h.mono a)
  exact ((s.at_key q a e).mp g).unique ((s.at_key q a e).mp h)

theorem Setup.keyAt_move (s : Setup r) (q : 1 < r.h) (a : j ≤ r.h)
    (e : m.lang.boundary j v) (l : k ≤ j)
    (b : Coincide t u 0 0 (6*v+6*(v+1))) :
    r.keyAt t k x ↔ r.keyAt u k x := by
  obtain ⟨w,h⟩ := edge_exists ((edge_bound e).mono l)
  have d := edge_le e (((edge ..).mp h).1.le.trans l)
  rw [s.at_key q (l.trans a) h,s.at_key q (l.trans a) h]
  exact b.move (by counting)

theorem Setup.keyStep_iff (s : Setup r) :
    r.keyStep i t j ↔ ∃ x, x ≤ r.m ∧ ∃ d, d ≤ 13 ∧
      r.keyAt t j x ∧ r.recent i j d ∧ r.keyAt t (j+1) (m.lang.cantor x (d+16)) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.keyStep,up s.mroom,up s.big]

theorem Setup.keyStep_move (s : Setup r) (q : 1 < r.h) (a : j ≤ r.h)
    (e : m.lang.boundary j v) (l : k < j)
    (b : Coincide t u 0 0 (6*v+6*(v+1))) (h : r.keyStep i t k) :
    r.keyStep i u k := by
  obtain ⟨x,p,d,f,g,c,rh⟩ := s.keyStep_iff.mp h
  exact s.keyStep_iff.mpr ⟨x,p,d,f,(s.keyAt_move q a e l.le b).mp g,c,
    (s.keyAt_move q a e (step l) b).mp rh⟩

theorem Setup.key_iff (s : Setup r) :
    r.key i x ↔ ∃ t, m.R.len t ≤ r.ell ∧ r.keyAt t 0 0 ∧
      (∀ j, j < r.h → r.keyStep i t j) ∧ r.keyAt t r.h x := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.key,someL,before s.hroom]
  exact ⟨fun ⟨t,_,l⟩ => ⟨t,l⟩,fun ⟨t,l⟩ => ⟨t,s.power_cap l.1,l⟩⟩


end
end Rank.Engine

