import Rank.Refusal

/-!
# Hypotheses on unannotated source words for the positive side
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory}


/-- Common lengths and the common initial piece. No test of the
checker refers to this structure. -/
structure Sheet (m : Engine) where
  total : m.X
  part : m.X
  group : m.X
  page : m.X
  depth : ℕ
  first : m.X → Tok

namespace Sheet

variable (J : Sheet m)
abbrev logsize := m.R.len J.total
abbrev region (w : Text h) : m.Page :=
  ⟨⟨w.code,0,fun _ => 0⟩,0,J.total,J.part,J.group,J.page⟩

structure Ready : Prop where
  big : 3 ≤ J.total
  key : PieceSize J.logsize J.part
  groups : Roof (J.logsize+3) J.part J.group
  pages : ∃ v, m.lang.boundary (m.R.half J.logsize) v ∧ Roof (v+1) J.group J.page
  phase : ∃ t, Mult J.page t ∧ t+J.part=J.total
  depth_pos : 0 < J.depth
  strict : J.part < J.total

/-- Conditions solely on literal digits, except for ordinary
unshared proof acceptance. No keys or auxiliary tapes are presumed. -/
structure Issued (a : Fm) (w : Text h) : Prop where
  proof : (W h).stream.accept (halfRating h).labels w ((W h).R.word (word a))
  len : size w = J.total
  limit : (word a).length+2 ≤ J.depth
  fixed : ∀ k, k < J.part → m.lang.token w.code k (J.first k)
  first_stop : ∀ k, k+1=J.part → m.lang.token w.code k .v
  site : ∀ k, k < J.total → ¬m.lang.token w.code k .tick →
    ∃ t, Mult J.page t ∧ t ≤ k ∧ k < t+J.part ∧ (t=0 ∨ t+J.part ≤ k+J.depth)
  last_stop : ∀ k, k < J.total → Mult J.part (k+1) →
    k+1 ≠ J.part → k+1 ≠ J.total → m.lang.token w.code k .tick

variable {J} {a : Fm}

theorem Ready.setup (d : J.Ready) (e : size w=J.total) : Setup (J.region w) := by
  have h : 4*(0+J.total)+1 ≤ m.R.len w.code := by rw [zero_add,word_len,e]
  refine ⟨d.big,h,d.key,?_,d.pages⟩
  rw [Engine.width]
  exact d.groups

theorem Ready.page_mult (d : J.Ready) : Mult J.part J.page := by
  obtain ⟨_,_,t⟩ := d.pages
  exact d.groups.1.trans t.1

theorem Ready.all (d : J.Ready) : Mult J.part J.total := by
  obtain ⟨t,e,b⟩ := d.phase
  rw [← b]
  exact (d.page_mult.trans e).next

theorem Ready.whole (d : J.Ready) (i : m.X) (g : Mult J.part i) (l : i < J.total) :
    i+J.part ≤ J.total := g.gap d.all l

variable {A : Fm}

theorem Issued.legal (a : J.Issued A w) : Legal w := by
  obtain ⟨_,b⟩ := get_last a.proof
  exact Good.legal a.proof.1 b.eq b.line.ends

theorem Issued.zone (a : J.Issued A w) (d : J.Ready) (l : i < J.total)
    (b : Mult J.part i) (k : i ≤ j) (u : j < i+J.part)
    (f : ¬m.lang.token w.code j .tick) :
    Mult J.page i ∧ (i=0 ∨ i+J.part ≤ j+J.depth) := by
  obtain ⟨t,r,y,h,c⟩ := a.site _ (u.trans_le (d.whole i b l)) f
  have e := d.page_mult.trans r
  have eq : t=i := (Floor.unique (i := j) ⟨e,y,h⟩ ⟨b,k,u⟩)
  exact eq ▸ And.intro r c

end Sheet


end
end Rank.Print

