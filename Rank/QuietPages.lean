import Rank.Landscape

/-!
# Every occupied group field starts at a page boundary in an aligned word
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory}


def Concentrated (w : Text h) (r : m.Page) :=
  ∀ k, k < r.m → ¬m.lang.token w.code k .tick →
    ∃ t, Mult r.page t ∧ t ≤ k ∧ k < t+r.h

theorem group_miss {c : Channel} (g : Block w r) (b : r.b=0) (f : Concentrated w r)
    (q : Start r r.group i) (a : Floor i r.page j)
    (t : ¬ Mult r.page i) (l : i ≤ k) (u : k < min (j+r.page) r.m) :
    ¬ Hit r c k := by
  rintro ⟨v,_,d,p⟩
  rw [g.eq,b,zero_add] at d
  have y : ¬ m.lang.token w.code k .tick := by
    intro e
    have z : v=0 := nibble_unique d ((token ..).mp e)
    subst v
    exact never_tick m c p
  obtain ⟨x,mx,z,hx⟩ := f k (u.trans_le (min_le_right ..)) y
  have jx := a.2.1.trans l
  have gh := g.setup.groups.1.pos g.setup.gp
  have hp := gh.trans g.setup.gpage
  have m1 : Floor k r.page j := ⟨a.1,jx,u.trans_le (min_le_left ..)⟩
  have m2 : Floor k r.page x :=
    ⟨mx,z,hx.trans_le (add_le_add le_rfl hp)⟩
  obtain rfl := m1.unique m2
  have ij : j < i := a.2.1.lt_of_ne (fun e => t (e ▸ a.1))
  exact hx (((add_le_add le_rfl gh).trans
    ((g.setup.pg.trans a.1).gap q.2 ij)).trans l)

theorem group_zero {c : Channel} (g : Block w r) (b : r.b=0) (f : Concentrated w r)
    (q : Start r r.group i) (t : ¬ Mult r.page i) (L : Book r c) : Group L i 0 := by
  obtain ⟨j,a⟩ := floor_exists (g.setup.small.mono q.1.le) g.setup.pp
  rw [group_eq q.1.le a]
  have l := le_min a.2.2.le q.1.le
  have e := (L.at_graph (Local.id m) (.fixed (L.f i))).up (L.small.mono (min_le_right ..)) l
    rfl (fun k lo hi p =>
      (((L.step k (hi.trans_le (min_le_right ..))).resolve_left
        (fun d => group_miss g b f q a t lo hi d.1)).2).trans p)
  exact (add_zero (L.f i)).trans e.symm

theorem group_bit {c : Channel} (g : Block w r) (b : r.b=0) (f : Concentrated w r)
    (u : i < r.stop) (z : Sharp.Bit m.R (r.groups c) i) :
    Near r r.page i := by
  obtain ⟨L⟩ := g.setup.book c h
  have check := g.good c
  have y := (g.setup.decode g.digits L h check).2.1
  have e := (g.setup.level g.setup.gp _).mp (counters_iff.mp check).2.1
  obtain ⟨j,d,q,a⟩ := e.2 i (by rw [base,b,mul_zero]; exact nn _) u z
  refine ⟨j,⟨d.1,?_⟩,q,a⟩
  by_contra t
  have cell := (y _ d _).mpr (group_zero g b f d t L)
  have s := (g.setup.cell_iff.mp cell).2
  obtain ⟨l,rfl⟩ := diff q
  rw [add_lt_add_iff_left] at a
  have x := bit_limit ((s.2 _ a).mp z)
  rw [lzero] at x
  exact x (nn _)

theorem page_bit {c : Channel} (g : Block w r) (b : r.b=0)
    (u : i < r.stop) (z : Sharp.Bit m.R (r.pages c) i) :
    Near r r.page i :=
  ((g.setup.level g.setup.pp _).mp (counters_iff.mp (g.good c)).2.2).2 i
    (by rw [base,b,mul_zero]; exact nn _) u z


end
end Rank.Print

