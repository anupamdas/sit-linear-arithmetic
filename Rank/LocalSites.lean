import Rank.Stack

/-!
# Window conditions on absolute positions and all piece terminators
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok} {J : Sheet m} {H : m.X} {K : ℕ}


def Site (J : Sheet m) (i : m.X) :=
  ∃ t, Mult J.page t ∧ t ≤ i ∧ i < t+J.part ∧
    (t=0 ∨ t+J.part ≤ i+J.depth) ∧
    (t=0 ∨ t+J.part=J.total ∨ i+1 < t+J.part)

def Placed (J : Sheet m) (start : m.X) (u : T m) :=
  ∀ i, i < size u → ¬m.lang.token u.code i .tick → Site J (start+i)

omit [Engine.Wide m] in
theorem Site.terminal (d : J.Ready) (s : Site J i) (a : Mult J.part (i+1)) :
    i+1=J.part ∨ i+1=J.total := by
  obtain ⟨t,h,k,b,_,v⟩ := s
  have g := d.page_mult.trans h
  have e : i+1=t+J.part := (step b).antisymm (g.gap a (k.trans_lt (lt_add_one _)))
  rcases v with rfl|p|p
  · exact .inl (by rw [e,zero_add])
  · exact .inr (e.trans p)
  exact (p.ne e).elim

theorem Placed.cat (a : Placed J i u) (b : Placed J (i+size u) v) : Placed J i (u ⋄ v) := by
  intro j l k
  rcases lt_or_ge j (size u) with d|d
  · exact a _ d (fun q => k ((initial d v _).mpr q))
  obtain ⟨t,rfl⟩ := diff d
  rw [Print.cat,add_lt_add_iff_left] at l
  rw [← add_assoc]
  exact b _ l (fun q => k ((after l u _).mpr q))

theorem Placed.ticks (J : Sheet m) (i j : m.X) : Placed J i (Warp.ticks j) := by
  intro k l q
  rw [ticks_size] at l
  exact (q (ticks_token l)).elim

theorem Placed.start (J : Sheet m) (h : Large J.part) : Placed J 0 (opener J.part) := by
  intro k l _
  rw [opener_size h] at l
  exact ⟨0,.zero _,nn _,by simpa using l,.inl rfl,.inl rfl⟩

theorem Placed.stop (p : J.Ready) (b : size x ≤ (J.depth:m.X))
    (q : (J.depth:m.X) ≤ J.part) (y : i+size x=J.total) : Placed J i x := by
  intro k l _
  obtain ⟨t,e,h⟩ := p.phase
  exact ⟨t,e,by counting [nn k],by counting,.inr (by counting [nn k]),.inr (.inl h)⟩


end
end Rank.Warp

