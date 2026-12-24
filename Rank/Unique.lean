import Rank.Ideal

/-!
# Uniqueness by sharp reverse induction on actual bits
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U}


namespace Ideal
variable (P : Ideal R w)

def remaining (r : m.Page) (j i : m.X) : Prop := ∀ v, v < j → i ≤ v → P.agrees r v

theorem scanned (r : m.Page) (z : Small j) : m.Scan (P.remaining r j) :=
  z.all_lt (b := fun i v => i ≤ v → P.agrees r v)
    (((Local.first m).le (Local.last m)).imp (P.scan r (Local.last m)))

/-- Backwards induction on the sharply bounded index. Its invariant
compares only bits of actual tapes, without quantifying over internal
words or relying on recursion on an internal syntax tree. -/
theorem unique (g : Block w r) (a : At w s x) (b : In s r)
    (f : Formed x) (c : Checked r U s) : P.remaining r s.stop s.start := by
  have t := (size_small w).mono a.bound
  refine (P.scanned r t).down t a.le (fun _ l u => (l u).elim) ?_
  intro i y z later j k e
  rcases e.eq_or_lt with rfl|l
  · have node' := (node ..).mp (c _ y z)
    by_cases d : (Span.mk (L := m.lang) i s.stop).head r.p
    · obtain ⟨j',d',v,q,vf⟩ := g.subtree a f y z d
      have e : Within ⟨i,j'⟩ s := ⟨y,d'⟩
      have ok := c.typed g a b f.1.1.clean e q vf.1
      have p : Later R r w ⟨i,j'⟩ := by
        intro u x l k' t' u'
        have u'' : u.start < u.stop := t'.nonempty_iff.mpr u'.1.1.ne
        exact (P.on_formula r t' u').mp (later _ (u''.trans_le (k'.trans d')) (step l))
      exact (P.on_formula r q vf).mpr (p.transfer g q (e.trans b) vf ok)
    · exact (P.off_head g (z.trans_le a.bound) d).mpr (node'.2 d)
  · exact later j k (step l)

end Ideal

structure Parsed (R : Rating h U) (r : m.Page) (w : Text h) (s : m.Pos) (x : Text h) : Prop where
  block : Block w r
  pos : At w s x
  place : In s r
  form : Formed x
  flags : ∀ ⦃t : m.Pos⦄ ⦃y : Text h⦄, Within t s → At w t y → Formed y →
    r.flags U t.start (R.val y)

theorem Block.read (g : Block w r) (R : Rating h U)
    (a : At w s x) (b : In s r) (clean : NoSep x) (p : r.parsed U s) :
    Parsed R r w s x := by
  have f := g.sorted a b clean p
  obtain ⟨P⟩ := R.ideal w
  have u := P.unique g a b f ((parsed g a).mp p).2
  refine ⟨g,a,b,f,?_⟩
  intro t y d q t'
  have l : t.start < t.stop := q.nonempty_iff.mpr t'.1.1.ne
  exact (P.on_formula r q t').mp (u _ (l.trans_le d.2) d.1)



end
end Rank.Print

