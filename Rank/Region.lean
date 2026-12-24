import Rank.Divisions
import Rank.Paint

/-!
# The three integer widths of a block
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {n h g : m.X} {r : m.Page}


theorem top (r : m.Page) : r.top = r.b+r.m := rfl
theorem base (r : m.Page) : r.base = 32*r.b := by read_terms [Region.base]
theorem stop (r : m.Page) : r.stop = 32*(r.b+r.m) := by read_terms [Region.stop,top]
theorem ell (r : m.Page) : r.ell = m.R.len r.m := rfl
theorem width (r : m.Page) : r.width = r.ell + 3 := by read_terms [Region.width]
theorem localWidth (r : m.Page) : r.localWidth = m.R.len (3*r.h+1)+1 := by
  read_terms [Region.localWidth]

def PieceSize (e h : m.X) :=
  (h = 1 ∧ m.R.len e ≤ 6) ∨ (1 < h ∧ h+5 = m.R.len e)

theorem PieceSize.pos (e : PieceSize n h) : 0 < h := by
  rcases e with ⟨rfl,_⟩|⟨a,_⟩
  · exact zero_lt_one
  · exact zero_lt_one.trans a

theorem PieceSize.le (e : PieceSize n h) (a : 0 < n) : h ≤ n := by
  rcases e with ⟨rfl,_⟩|⟨_,b⟩
  · exact pos_iff.mp a
  · exact le_self_add.trans (b.le.trans (lle_self _))

theorem PieceSize.unique (e : PieceSize n g) (f : PieceSize n h) : g = h := by
  rcases e with ⟨a,b⟩|⟨a,b⟩ <;> rcases f with ⟨c,d⟩|⟨c,d⟩ <;> counting

theorem size_exists (n : m.X) : ∃ h, PieceSize n h := by
  rcases le_or_gt (m.R.len n) 6 with l|l
  · exact ⟨1,.inl ⟨rfl,l⟩⟩
  obtain ⟨v,t⟩ := diff (show 5 ≤ m.R.len n by counting)
  exact ⟨v,.inr ⟨by counting,by counting⟩⟩

theorem scale_exists (a : 3 ≤ n) :
    ∃ v, m.lang.boundary (m.R.half (m.R.len n)) v ∧ v+1 ≤ n := by
  obtain ⟨v,e⟩ := edge_exists ((length_small n).mono (hle _))
  have b := lpos (show 0 < n by counting)
  have l := (hfloor (m.R.len n)).1
  refine ⟨v,e,step (lreflect ?_)⟩
  rw [((edge ..).mp e).1]
  by_contra! f; counting

/-- The arithmetic parameters of an existing block, without any
assumption about its content or the supplied checking tapes. -/
structure Setup (r : m.Page) : Prop where
  size : 3 ≤ r.m
  room : 4*(r.b+r.m)+1 ≤ m.R.len r.p
  key : PieceSize r.ell r.h
  groups : Roof r.width r.h r.group
  pages : ∃ v, m.lang.boundary (m.R.half r.ell) v ∧ Roof (v+1) r.group r.page

namespace Setup

theorem mroom (s : Setup r) : r.m ≤ m.R.len r.p := by
  have e := s.room
  counting [nn r.m,nn r.b]

theorem small (s : Setup r) : Small r.m :=
  (length_small r.p).mono s.mroom

theorem big (s : Setup r) : 13 ≤ m.R.len r.p := by
  have e := s.room
  have d := s.size
  counting [nn r.b]

theorem ep (s : Setup r) : 0 < r.ell :=
  lpos (by have := s.size; counting)

theorem em (r : m.Page) : r.ell ≤ r.m := lle_self _

theorem hm (s : Setup r) : r.h ≤ r.m := (s.key.le s.ep).trans (em _)
theorem hp (s : Setup r) : 0 < r.h := s.key.pos
theorem hroom (s : Setup r) : r.h ≤ m.R.len r.p := s.hm.trans s.mroom

theorem wg (s : Setup r) : r.width ≤ r.group := s.groups.2.1
theorem gp (s : Setup r) : 0 < r.group := by
  have h := s.wg
  rw [width] at h
  counting [nn r.ell]

theorem pp (s : Setup r) : 0 < r.page := by
  obtain ⟨v,_,_,l,_⟩ := s.pages
  counting [nn v]

theorem gpage (s : Setup r) : r.group ≤ r.page := by
  obtain ⟨_,_,d⟩ := s.pages
  exact d.1.pos s.pp

theorem gbound (s : Setup r) : r.group ≤ 3*r.m := by
  have h := s.groups.2.2
  rw [width] at h
  counting [s.hm,em r,s.size]
theorem pbound (s : Setup r) : r.page ≤ 4*r.m := by
  obtain ⟨v,q,_,_,l⟩ := s.pages
  obtain ⟨u,d,b⟩ := scale_exists s.size
  have eq := edge_unique q d
  counting [s.gbound]

theorem proom (s : Setup r) : r.page ≤ m.R.len r.p := by
  have h := s.room
  counting [s.pbound,nn r.b]
theorem groom (s : Setup r) : r.group ≤ m.R.len r.p := s.gpage.trans s.proom

end Setup


end
end Rank.Engine

