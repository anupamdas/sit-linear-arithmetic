import Rank.Decode

/-!
# Agreement of both stored suffix levels in every level-zero model
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {i j k x y z d t : m.X}

open Blocks.Plain

abbrev Groups (L : Book r c) := Ready r (r.groups c) r.group (Group L)
abbrev Pages (L : Book r c) := Ready r (r.pages c) r.page (PageValue L)

theorem Setup.group_step (s : Setup r) (cl : Clean r) (h : r.tableOK c)
    (L : Book r c) (u : m.Upper) (a : Start r r.group i)
    (n : Start r r.group (i+r.group) → Correct r (r.groups c) (Group L) (i+r.group)) :
    r.groupOK c i ↔ Correct r (r.groups c) (Group L) i := by
  obtain ⟨k,l⟩ := floor_exists (s.small.mono a.1.le) s.pp
  rw [s.groupOK]
  constructor
  · rintro ⟨j,_,x,_,y,_,rfl,p,q,e⟩ z
    have w := (s.whole_group cl L h u a.2 a.1).mp p
    have b := (s.nextGroup_iff L a l n).mp q
    rw [group_eq a.1.le l]
    exact ⟨fun t => by rw [s.cell_unique t e]; exact w.join b,
      fun t => by rw [t.unique (w.join b)]; exact e⟩
  · intro b
    obtain ⟨x,p,_⟩ := L.diff (le_min (show i ≤ i+r.group from le_self_add) a.1.le) (min_le_right ..)
    obtain ⟨y,q,_⟩ := L.diff (min_le_min_right r.m (s.to_page_edge a l)) (min_le_right ..)
    exact ⟨_,min_le_right ..,x,p.bound,y,q.bound,rfl,
      (s.whole_group cl L h u a.2 a.1).mpr p,
      (s.nextGroup_iff L a l n).mpr q,(b _).mpr ((group_eq a.1.le l).mpr (p.join q))⟩

theorem Setup.page_step (s : Setup r) (gr : Groups L) (a : Start r r.page i)
    (n : Start r r.page (i+r.page) → Correct r (r.pages c) (PageValue L) (i+r.page)) :
    r.pageOK c i ↔ Correct r (r.pages c) (PageValue L) i := by
  have f : Floor i r.page i := ⟨a.2,le_rfl,lt_add_of_pos_right _ s.pp⟩
  have g (z) := (gr i ⟨a.1,s.pg.trans a.2⟩ z).trans (group_eq a.1.le f)
  rw [s.pageOK]
  constructor
  · rintro ⟨x,_,y,_,p,q,e⟩ z
    have w := (g x).mp p
    have b := (Setup.nextPage_iff L a n).mp q
    unfold PageValue
    exact ⟨fun t => by rw [s.cell_unique t e]; exact w.join b,
      fun t => by rw [t.unique (w.join b)]; exact e⟩
  · intro b
    obtain ⟨x,p,_⟩ := L.diff (le_min (show i ≤ i+r.page from le_self_add) a.1.le)
      (min_le_right ..)
    obtain ⟨y,q,_⟩ := L.diff (min_le_right (i+r.page) r.m) le_rfl
    exact ⟨x,p.bound,y,q.bound,(g _).mpr p,(Setup.nextPage_iff L a n).mpr q,
      (b _).mpr (p.join q)⟩

theorem counters_iff : r.counters c ↔ r.tableOK c ∧
    r.levelOK (r.groups c) r.group (r.groupOK c) ∧
    r.levelOK (r.pages c) r.page (r.pageOK c) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.counters]

theorem Setup.decode (s : Setup r) (cl : Clean r) (L : Book r c)
    (u : m.Upper) (h : r.counters c) : r.tableOK c ∧ Groups L ∧ Pages L := by
  obtain ⟨t,g,p⟩ := counters_iff.mp h
  have f : Groups L := (s.group_plan L).decode s s.gp
    (fun i a n => (s.group_step cl t L u a n).mp (((s.level s.gp _).mp g).1 i a))
  exact ⟨t,f,(page_plan L).decode s s.pp
    fun i a n => (s.page_step f a n).mp (((s.level s.pp _).mp p).1 i a)⟩

theorem Setup.encode (s : Setup r) (cl : Clean r) (u : m.Upper)
    (p : Prepared L (r.table c))
    (g : Submission r r.group (Group L) (r.groups c))
    (b : Submission r r.page (PageValue L) (r.pages c)) : r.counters c := by
  have t := p.tableOK s cl
  have gr := g.ready s (fun _ e => s.group_exists L e.1)
  have pr := b.ready s (fun _ e => page_exists L e.1)
  exact counters_iff.mpr ⟨t,
    g.level s s.gp (fun i a => (s.group_step cl t L u a (gr _)).mpr (gr i a)),
    b.level s s.pp (fun i a => (s.page_step gr a (pr _)).mpr (pr i a))⟩


end
end Rank.Engine

