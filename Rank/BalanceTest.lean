import Rank.OldCounts

/-!
# Balance of every span in a checked block
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel}


open Sharp.Grammar
abbrev NoSep (w : Text h) := (W h).stream.clean w
abbrev Formed (x : Text h) := tallies.form (W h) x
abbrev Root (x : Text h) := tallies.candidate (W h) x

structure Block (w : Text h) (r : m.Page) : Prop where
  setup : Setup r
  eq : r.p = w.code
  digits : Engine.Clean r
  good : ∀ c, r.counters c

abbrev area (r : m.Page) : m.Pos := ⟨r.b,r.top⟩
abbrev In (s : m.Pos) (r : m.Page) := Within s (area r)

theorem Block.high (g : Block w r) : r.top ≤ size w := by
  have t := g.setup.room
  rw [g.eq,word_len] at t
  rw [top]
  by_contra! v
  counting

theorem Block.with_book (g : Block w r) (a : At w s x) (b : In s r)
    (L : Book r c) (v : m.X) :
    r.diff c s.start s.stop v ↔ volume c x = v := by
  obtain ⟨i,e⟩ := diff (show r.b ≤ s.start from b.1)
  obtain ⟨j,f⟩ := diff ((show r.b ≤ s.start from b.1).trans a.le)
  have hl : i ≤ j := (add_le_add_iff_left _).mp (e.le.trans (a.le.trans f.ge))
  have hr : j ≤ r.m := (add_le_add_iff_left r.b).mp (f.le.trans b.2)
  have d := delta_volume L a g.eq e f hr
  have t := g.setup.diff_at (x := v) g.digits L h (g.good c) hl hr
  rw [e,f] at t
  exact t.trans ⟨fun p => d.unique p,by rintro rfl; exact d⟩

theorem Block.interval (g : Block w r) (a : At w s x) (b : In s r)
    (c : Channel) (v : m.X) :
    r.diff c s.start s.stop v ↔ volume c x = v := by
  obtain ⟨L⟩ := g.setup.book c h
  exact g.with_book a b L v

theorem Block.volume_le (g : Block w r) (a : At w s x) (b : In s r)
    (c : Channel) : volume c x ≤ r.m := by
  obtain ⟨i,e⟩ := diff (show r.b ≤ s.start from b.1)
  obtain ⟨j,f⟩ := diff ((show r.b ≤ s.start from b.1).trans a.le)
  have hr : j ≤ r.m := (add_le_add_iff_left r.b).mp (f.le.trans b.2)
  obtain ⟨L⟩ := g.setup.book c h
  exact (delta_volume L a g.eq e f hr).bound

theorem Block.balance (g : Block w r) (a : At w s x) (b : In s r)
    (k : m.X → m.X → Prop) :
    r.balance s k ↔ k (volume .branch x + volume .extra x) (volume .leaf x) := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.balance,up g.setup.mroom,g.interval a b]
  exact ⟨by rintro ⟨_,_,_,_,_,_,rfl,rfl,rfl,z⟩; exact z,
    fun e => ⟨_,g.volume_le a b .branch,_,g.volume_le a b .extra,
      _,g.volume_le a b .leaf,rfl,rfl,rfl,e⟩⟩

theorem weight_pos (x : Text h) : (tallies.weight (W h)).pos x =
    volume .branch x + volume .extra x := add h _ _
theorem weight_neg (x : Text h) : (tallies.weight (W h)).neg x =
    volume .leaf x := rfl

theorem Block.score (g : Block w r) (a : At w s x) (b : In s r) :
    r.balance s (fun x y => m.lang.eq (m.lang.succ x) y) ↔
      (tallies.weight (W h)).neg x =
        (W h).R.addFn ((tallies.weight (W h)).pos x) ((W h).R.emb 1) := by
  rw [g.balance a b,weight_pos,weight_neg,add,(W h).h.emb_one]
  exact eq_comm

theorem Block.before (g : Block w r) (a : At w s x) (b : In s r) :
    r.balance s (fun x y => m.lang.le y x) ↔
      (W h).M.le ((tallies.weight (W h)).neg x) ((tallies.weight (W h)).pos x) := by
  rw [g.balance a b,weight_pos,weight_neg]; exact Iff.rfl


end
end Rank.Print

