import Rank.Filtered

/-!
# Literal spelling and line boundaries are preserved by compaction
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory} {L : Retained w I n}


namespace Copied
variable (c : Copied L v)
include c

theorem begins (p : Verified w I U) (d : Beg w j) (b : j ≤ size w) :
    Beg v (L.f j) := by
  rcases (nn (L.f j)).eq_or_lt with z|z
  · exact .inl z.symm
  obtain ⟨r,g⟩ := pred z
  have l : r < L.f j := (lt_add_one r).trans_eq g
  obtain ⟨i,u,s,y⟩ := L.select (l.trans_le (L.mono b le_rfl))
  have e : i < j := lt_of_not_ge (fun a => l (y ▸ L.mono a u.le))
  refine .inr ⟨r,g,?_⟩
  rw [← y,← c.bar u s]
  rcases (step e).eq_or_lt with e'|e'
  · rcases d with t|⟨k,t,f⟩
    · exfalso; counting [nn i]
    rw [add_right_cancel (e'.trans t.symm)]
    exact f
  obtain ⟨a,_,o,_,q,li,ib,t⟩ := (show Keep w I n i from s)
  rcases (step ib).eq_or_lt with v|v
  · exact p.bar u ((flag_next ..).mp (v.symm ▸ q.right))
  have t' := (q.keep (li.trans le_self_add) v).mpr t
  have z' := L.strict t' e' b
  rw [L.rise u s] at z'
  exfalso; counting

theorem same (a : At w s x) (f : Zone w I i j) (r : j<i+n)
    (lo : i ≤ s.start) (hi : s.stop ≤ j) :
    At v ⟨L.f s.start,L.f s.stop⟩ x := by
  have t := hi.trans f.hi
  obtain ⟨y,b⟩ := at_exists v (L.mono a.le t) ((L.mono t le_rfl).trans c.len.ge)
  have u := L.equal f r lo (a.le.trans hi)
  have z := L.equal f r (lo.trans a.le) hi
  have ey : L.f s.start+size y = L.f s.stop := b.end_eq
  have eq : size x = size y := by counting [a.end_eq]
  suffices x=y by rwa [this]
  apply (a.compare b eq).mp
  intro d g
  have l := (add_lt_add_left g s.start).trans_eq a.end_eq
  have p := c.copy _ (l.trans_le t)
    ((f.keep (lo.trans le_self_add) (l.trans_le hi)).mpr r)
  obtain ⟨k,hk⟩ := nibble_exists w (s.start+d)
  have e : L.f s.start+d = L.f (s.start+d) := by
    counting [L.equal f r (lo.trans le_self_add) (l.le.trans hi)]
  change m.lang.sameDigit w.code (s.start+d) v.code (L.f s.start+d)
  rw [e]
  exact (same_iff hk ((p k).mp hk)).mpr rfl

theorem written (p : Verified w I U) (f : Zone w I i j) (r : j<i+n)
    (a : Written w k x) (lo : i < k) (hi : k ≤ j) : Written v (L.f k) x := by
  obtain ⟨s,d,rfl,t⟩ := a
  have y := d.right_of (p.before (f.lt.le.trans f.hi) f.left) (next_iff.mp lo)
  have u := (f.keep (next_iff.mp lo) (step_iff.mp hi)).mpr r
  have b := c.same t f r y (le_self_add.trans hi)
  have q := L.strict u d.hi le_rfl
  exact ⟨⟨_,_⟩,⟨b.le,q.trans_eq c.len.symm,c.begins p d.begins (d.le.trans d.hi.le),
    (c.bar d.hi u).mp d.ends,b.clean.mpr (d.nosep t)⟩,(L.rise d.hi u).symm,b⟩
end Copied


end
end Rank.Print

