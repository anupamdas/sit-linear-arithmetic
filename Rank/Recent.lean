import Rank.Setup

/-!
# Reversing the final short piece before padding
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {p i u v j d : m.X}


def Clean (r : m.Page) :=
  ∀ i, i < r.m → ∃ d, d ≤ 13 ∧ m.lang.nibble r.p (r.b+i) d

theorem nibble (p i d : m.X) : m.lang.nibble p i d ↔
    m.R.msp p (4*i) = d+16*(m.R.msp p (4*(i+1))) := by
  read_terms [Language.nibble]

theorem nibble_unique (h : m.lang.nibble p i d) (g : m.lang.nibble p i v) :
    d = v := add_right_cancel (((nibble ..).mp h).symm.trans ((nibble ..).mp g))

theorem fill_iff (r : m.Page) (i u : m.X) :
    r.fill i u ↔ min (i+r.h) r.m = i+u := shorter_iff .. 

theorem fill_exists (r : m.Page) (l : i ≤ r.m) :
    ∃ u, u ≤ r.h ∧ i+u ≤ r.m ∧ r.fill i u := by
  obtain ⟨u,h⟩ := diff (le_min (show i ≤ i+r.h from le_self_add) l)
  exact ⟨u,(add_le_add_iff_left i).mp (h.le.trans (min_le_left ..)),
    h.le.trans (min_le_right ..),(fill_iff ..).mpr h.symm⟩

theorem filled (g : r.fill i u) : u ≤ r.h ∧ i+u ≤ r.m :=
  ⟨(add_le_add_iff_left i).mp (((fill_iff ..).mp g).ge.trans (min_le_left ..)),
    ((fill_iff ..).mp g).ge.trans (min_le_right ..)⟩

theorem fill_unique (g : r.fill i u) (a : r.fill i v) : u = v :=
  add_left_cancel (((fill_iff ..).mp g).symm.trans ((fill_iff ..).mp a))

theorem Setup.recent_iff (s : Setup r) (g : r.fill i u) :
    r.recent i j d ↔ d ≤ 13 ∧
      ((u ≤ j ∧ d = 0) ∨ ∃ k, k < u ∧ k+j+1 = u ∧ m.lang.nibble r.p (r.b+(i+k)) d) := by
  read_terms [Region.recent,Language.digitRange,up s.hroom]
  constructor
  · rintro ⟨a,v,_,h,t⟩
    obtain rfl := fill_unique g h
    rw [inside ((filled g).1.trans s.hroom)] at t
    exact ⟨a,t⟩
  · rintro ⟨a,t⟩
    refine ⟨a,u,(filled g).1,g,?_⟩
    rw [inside ((filled g).1.trans s.hroom)]
    exact t

theorem Setup.recent_exists (s : Setup r) (c : Clean r) (l : i < r.m) (j : m.X) :
    ∃ d, r.recent i j d := by
  obtain ⟨u,_,b,g⟩ := fill_exists r l.le
  rcases le_or_gt u j with f|f
  · exact ⟨0,(s.recent_iff g).mpr ⟨nn _,.inl ⟨f,rfl⟩⟩⟩
  obtain ⟨k,a⟩ := diff (step f)
  have h : k < u := by counting [nn j]
  obtain ⟨d,z,rh⟩ := c (i+k) (by counting)
  exact ⟨d,(s.recent_iff g).mpr ⟨z,.inr ⟨k,h,by counting,rh⟩⟩⟩

theorem Setup.recent_unique (s : Setup r)
    (h : r.recent i j d) (f : r.recent i j v) : d = v := by
  have e := h
  unfold Region.recent at e
  rw [bothL,up s.hroom] at e
  obtain ⟨_,u,_,a⟩ := e
  have g := ((bothL m _ _).mp a).1
  rcases (s.recent_iff g).mp h with ⟨_,⟨z,rfl⟩|⟨k,_,b,r⟩⟩ <;>
    rcases (s.recent_iff g).mp f with ⟨_,⟨w,rfl⟩|⟨t,_,l,y⟩⟩
  · rfl
  · exfalso; counting [nn t]
  · exfalso; counting [nn k]
  · have eq : k = t := by counting
    subst t
    exact nibble_unique r y

theorem recent_limit (h : r.recent i j d) : d ≤ 13 := by
  rw [Region.recent,bothL,Language.digitRange,lle,num,Nat.cast_ofNat] at h
  exact h.1


end
end Rank.Engine

