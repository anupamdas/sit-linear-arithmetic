import Rank.Endpoints

/-!
# Soundness and completeness of the entire numbered scan
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


theorem Block.base_le (_g : Block w r) : r.b ≤ r.top := by rw [top]; exact le_self_add

theorem Block.at_number (g : Block w r) (L : Marks w) (j : m.X) :
    r.atNumber U j ↔ ∃ s : m.Pos, r.b ≤ s.start ∧ s.stop < r.top ∧
      RangeLine w s ∧ s.start < s.stop ∧ L.Delta (s.stop+1) r.top j ∧ r.checked U s := by
  have bh := top_bound g
  rw [Region.atNumber,betweenL]
  constructor
  · rintro ⟨a,_,_,e,z⟩
    rw [inside bh] at z
    obtain ⟨b,d,t⟩ := z
    rw [bothL,numbered (s := ⟨a,b⟩) g L e d] at t
    exact ⟨⟨a,b⟩,e,d,t.1.1.1,t.1.1.2,t.1.2,t.2⟩
  · rintro ⟨s,e,d,z,l,k,c⟩
    refine ⟨s.start,z.le.trans (d.le.trans bh),z.le.trans d.le,e,?_⟩
    rw [inside bh]
    exact ⟨s.stop,d,(bothL ..).mpr ⟨(numbered g L e d j).mpr ⟨⟨z,l⟩,k⟩,c⟩⟩

theorem Block.lines_iff (g : Block w r) (L : Marks w) :
    r.lines U ↔ ∃ n, 0 < n ∧ L.Delta r.b r.top n ∧ ∀ j, j < n → r.atNumber U j := by
  rw [Region.lines,up g.setup.mroom]
  apply exists_congr
  intro n
  rw [all_cons,all_cons,all_cons,all_nil,and_true,llt,zero,g.count L le_rfl g.base_le,beforeL]
  constructor
  · rintro ⟨b,z,t,f⟩
    exact ⟨z,t,fun j l => f _ (l.le.trans (b.trans g.setup.mroom)) l⟩
  · rintro ⟨z,t,f⟩
    have d := t.le g.base_le g.high
    rw [top] at d
    exact ⟨(add_le_add_iff_left _).mp d,z,t,fun j _ => f j⟩

/-- This argument also rules out empty segments. A separator has a
rank even if its preceding segment was empty. Some nonempty checked
segment must have that rank, hence the very same endpoints. -/
theorem Block.all_checked (g : Block w r) (p : r.lines U)
    (d : RangeLine w s) (e : r.b ≤ s.stop) (l : s.stop < r.top) :
    r.b ≤ s.start ∧ s.start < s.stop ∧ r.checked U s := by
  obtain ⟨L⟩ := numbers w
  obtain ⟨n,_,t,f⟩ := (g.lines_iff L).mp p
  obtain ⟨j,z,k⟩ := index_exists L e l g d.ends t
  obtain ⟨u,b,y,a,v,q,w⟩ := (g.at_number L _).mp (f _ z)
  have eq := d.unique a (rank_unique L g l y d.ends a.ends k q)
  subst u
  exact ⟨b,v,w⟩

theorem Block.complete_lines (g : Block w r) (endAt : ∃ i, i+1 = r.top ∧ Bar w i)
    (start : Beg w r.b) (p : ∀ s, RangeLine w s → In s r → s.start < s.stop ∧ r.checked U s) :
    r.lines U := by
  obtain ⟨L⟩ := numbers w
  obtain ⟨n,d,_⟩ := L.diff g.base_le g.high
  rw [g.lines_iff L]
  have f : L.f r.b + n = L.f r.top := d
  obtain ⟨i,e,y⟩ := endAt
  have l : r.b ≤ i := next_iff.mp ((lt_of_lt_of_eq
    (show r.b < r.b + r.m by counting [g.setup.size])
    (show r.b+r.m=r.top from rfl)).trans_eq e.symm)
  have t := ((lt_add_one i).trans_eq e)
  refine ⟨n,?_,d,?_⟩
  · have u := (Marks.mono L l (t.le.trans g.high)).trans_lt (Marks.strict L t g.high y)
    counting
  intro j z
  have k : L.f r.b+j < L.f r.top := (add_lt_add_left z _).trans_eq f
  obtain ⟨v,a,b,bar,q⟩ := Marks.select L g.base_le g.high k
  obtain ⟨u,h⟩ := findLine (b.trans_le g.high) bar
  have le := h.right_of start a
  have chk := p _ h ⟨le,b.le⟩
  exact (g.at_number L _).mpr ⟨_,le,b,h,chk.1,q,chk.2⟩


end
end Rank.Print

