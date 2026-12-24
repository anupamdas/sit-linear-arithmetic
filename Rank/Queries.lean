import Rank.CheckedTiers

/-!
# The sharp queries of the printed checker compute true interval counts
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {i j k x y z d t : m.X}

open Blocks.Plain

theorem Setup.counter (s : Setup r) (e : i ≤ r.m) :
    r.counter c i x ↔ (i = r.m ∧ x = 0) ∨ (i < r.m ∧
      ∃ j, j ≤ i ∧ ∃ k, k ≤ i ∧ ∃ a, a ≤ r.m ∧ ∃ b, b ≤ r.m ∧ ∃ z, z ≤ r.m ∧
        m.lang.gridPoint r.p i r.group j ∧ m.lang.gridPoint r.p i r.page k ∧
        r.cell (r.groups c) j a ∧ r.nextPage c k b ∧ r.groupPrefix c j i z ∧ x+z=a+b) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.counter,up (e.trans s.mroom),up s.mroom]

theorem Setup.query (s : Setup r) (cl : Clean r) (L : Book r c) (u : m.Upper)
    (h : r.counters c) (e : i ≤ r.m) : r.counter c i x ↔ L.Delta i r.m x := by
  obtain ⟨t,g,p⟩ := s.decode cl L u h
  rw [s.counter e]
  rcases e.eq_or_lt with rfl|l
  · rw [L.delta_zero]
    exact ⟨fun a => (a.resolve_right (fun v => v.1 (le_refl r.m))).2,fun a => .inl ⟨rfl,a⟩⟩
  obtain ⟨j,gl⟩ := floor_exists (s.small.mono e) s.gp
  obtain ⟨k,pl⟩ := floor_exists (s.small.mono e) s.pp
  have gj : Start r r.group j := ⟨gl.2.1.trans_lt l,gl.1⟩
  have pk : Start r r.page k := ⟨pl.2.1.trans_lt l,pl.1⟩
  have rg : Range r j i := ⟨gl.2.1,e,gl.2.2.le,s.groups.1.trans gl.1⟩
  have gj' (y) := (g j gj y).trans (group_eq gj.1.le (gl.nested pl s.pg))
  have pk' (y) := Setup.nextPage_iff (y := y) L pk (p _)
  constructor
  · rintro (⟨a,_⟩|⟨_,j',b,k',d,y,_,w,_,z,_,a,f,cy,cw,cz,eq⟩)
    · exact (l a.ge).elim
    have tj := gl.unique ((floor_iff (b.trans (e.trans s.mroom)) s.gp).mp a)
    have tk := pl.unique ((floor_iff (d.trans (e.trans s.mroom)) s.pp).mp f)
    subst j' k'
    have a' := ((gj' y).mp cy).join ((pk' w).mp cw)
    rw [add_comm x z] at eq
    exact (show L.Delta j r.m (z+x) by rw [eq]; exact a').drop
      ((s.group_iff cl L t u rg).mp cz)
  · intro a
    obtain ⟨y,v,_⟩ := L.diff (le_min (gl.2.1.trans pl.2.2.le) gj.1.le) (min_le_right ..)
    obtain ⟨w,b,_⟩ := L.diff (min_le_right (k+r.page) r.m) le_rfl
    obtain ⟨z,d,_⟩ := L.diff gl.2.1 e
    refine .inr ⟨l,j,gl.2.1,k,pl.2.1,y,v.bound,w,b.bound,z,d.bound,
      (floor_iff (gj.1.le.trans s.mroom) s.gp).mpr gl,
      (floor_iff (pk.1.le.trans s.mroom) s.pp).mpr pl,(gj' _).mpr v,
      (pk' _).mpr b,(s.group_iff cl L t u rg).mpr d,?_⟩
    rw [add_comm x z]
    exact (d.join a).unique (v.join b)

theorem Setup.count (s : Setup r) (cl : Clean r) (L : Book r c) (u : m.Upper)
    (h : r.counters c) : r.count c i x ↔
      ∃ j, j ≤ r.m ∧ r.b+j = i ∧ L.Delta j r.m x := by
  read_terms [Region.count,up s.mroom]
  apply exists_congr
  intro j
  exact and_congr_right fun l => and_congr_right fun _ => s.query cl L u h l

theorem Setup.count_at (s : Setup r) (cl : Clean r) (L : Book r c) (u : m.Upper)
    (h : r.counters c) (e : i ≤ r.m) : r.count c (r.b+i) x ↔ L.Delta i r.m x := by
  rw [s.count cl L u h]
  constructor
  · rintro ⟨j,_,g,t⟩
    rw [← add_left_cancel g]
    exact t
  · exact fun t => ⟨i,e,rfl,t⟩

theorem Setup.diff_at (s : Setup r) (cl : Clean r) (L : Book r c) (u : m.Upper)
    (h : r.counters c) (a : i ≤ j) (e : j ≤ r.m) :
    r.diff c (r.b+i) (r.b+j) x ↔ L.Delta i j x := by
  read_terms [Region.diff,up s.mroom,s.count_at cl L u h e,s.count_at cl L u h (a.trans e)]
  constructor
  · rintro ⟨_,_,d,g⟩
    exact g.take d
  · intro g
    obtain ⟨v,d,_⟩ := L.diff e le_rfl
    exact ⟨v,d.bound,d,g.join d⟩


end
end Rank.Engine

