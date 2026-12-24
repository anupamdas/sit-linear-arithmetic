import Rank.Queries

/-!
# Construction and soundness for the literal twelve counter tapes
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {c : Blocks.Plain.Channel} {L : Book r c} {i j k x y z d t : m.X}

open Blocks.Plain

/-- All four sets of auxiliary tapes. The token word is unchanged. -/
structure Directory (m : Engine) where
  rows : Channel → m.X
  groups : Channel → m.X
  pages : Channel → m.X

def Directory.size (b : Directory m) (n : m.X) :=
  ∀ c, m.R.len (b.rows c) ≤ 32*n ∧ m.R.len (b.groups c) ≤ 32*n ∧
    m.R.len (b.pages c) ≤ 32*n

def Directory.loaded (b : Directory m) (x : m.Source) :=
  ∀ c, x.table c = b.rows c ∧ x.groups c = b.groups c ∧ x.pages c = b.pages c

def reload (r : m.Page) (a : m.X) (f : ℕ → m.X) : m.Page :=
  ⟨⟨r.p,a,f⟩,r.b,r.m,r.h,r.group,r.page⟩

theorem Setup.reload_ok (s : Setup r) (a : m.X) (f : ℕ → m.X) : Setup (reload r a f) :=
  ⟨s.size,s.room,s.key,s.groups,s.pages⟩

theorem Setup.three (s : Setup r) (cl : Clean r) (u : m.Upper) (c : Channel) :
    ∃ t g p, (m.R.len t ≤ 32*r.top ∧ m.R.len g ≤ 32*r.top ∧ m.R.len p ≤ 32*r.top) ∧
      ∀ (a : m.X) (f : ℕ → m.X), (reload r a f).table c = t →
        (reload r a f).groups c = g → (reload r a f).pages c = p →
        (reload r a f).counters c := by
  obtain ⟨L⟩ := s.book c u
  obtain ⟨t,dt,ht⟩ := s.table cl L u
  obtain ⟨g,dg,hg⟩ := (s.group_plan L).submit s s.gp s.wg u
  obtain ⟨p,dp,hp⟩ := (page_plan L).submit s s.pp (s.wg.trans s.gpage) u
  refine ⟨t,g,p,?_,?_⟩
  · rw [top]
    rw [base] at dt dg dp
    exact ⟨by counting [nn r.m],by counting [nn r.m],by counting [nn r.m]⟩
  intro a f e d z
  apply Setup.encode (r := reload r a f) (c := c) (L := L) (s.reload_ok a f) cl u
  · rw [e]; exact ht
  · rw [d]; exact hg
  · rw [z]; exact hp

theorem Setup.directory (s : Setup r) (cl : Clean r) (u : m.Upper) :
    ∃ b : Directory m, b.size r.top ∧
      ∀ (a : m.X) (f : ℕ → m.X), b.loaded (reload r a f).toInput →
        ∀ c, (reload r a f).counters c := by
  choose t g p b f using s.three cl u
  exact ⟨⟨t,g,p⟩,b,fun a k h c => f c a k (h c).1 (h c).2.1 (h c).2.2⟩

/-- Every accepted lookup on a true interval is unique and agrees with
the level-zero compressed counter for the same printed channel. -/
theorem Setup.counter_correct (s : Setup r) (cl : Clean r) (u : m.Upper) (h : r.counters c) :
    ∃ L : Book r c, ∀ i j, i ≤ j → j ≤ r.m → ∀ v,
      r.diff c (r.b+i) (r.b+j) v ↔ L.f i + v = L.f j := by
  obtain ⟨L⟩ := s.book c u
  exact ⟨L,fun _ _ a e _ => s.diff_at cl L u h a e⟩

theorem Setup.balance (s : Setup r) (cl : Clean r) (u : m.Upper)
    (h : ∀ c, r.counters c) (B : Book r .branch) (E : Book r .extra) (T : Book r .leaf)
    (a : i ≤ j) (e : j ≤ r.m) (k : m.X → m.X → Prop) :
    r.balance ⟨r.b+i,r.b+j⟩ k ↔ ∃ x y z, B.Delta i j x ∧ E.Delta i j y ∧
      T.Delta i j z ∧ k (x+y) z := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.balance,up s.mroom,s.diff_at cl B u (h _) a e,
    s.diff_at cl E u (h _) a e,s.diff_at cl T u (h _) a e]
  exact ⟨fun ⟨x,_,y,_,z,_,p⟩ => ⟨x,y,z,p⟩,
    fun ⟨x,y,z,p,q,l,t⟩ => ⟨x,p.bound,y,q.bound,z,l.bound,p,q,l,t⟩⟩


end
end Rank.Engine

