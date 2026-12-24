import Rank.Added

/-!
# Last-line decomposition for arbitrary internal streams
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


theorem previous_line (g : holds w) (l : w ≠ nil m) :
    ∃ v x, w = snoc v x ∧ holds v ∧ legal x ∧ (S0 m).ok (lab m) v x := by
  have a := At.whole w
  rcases a.breakAt.mpr g.1 with h|⟨i,f,t⟩
  · exact (l ((size_zero_iff _).mp h)).elim
  have iw : i < size w := (lt_add_one i).trans_eq f
  obtain ⟨j,u⟩ := findLine iw t
  obtain ⟨v,k⟩ := at_exists w (nn j) (u.le.trans iw.le)
  obtain ⟨x,b⟩ := at_exists w u.le iw.le
  have z : (S0 m).breakAt v := k.breakAt.mp u.begins
  have q := u.position b k
  rw [show (⟨j,i⟩:m.Pos).stop + 1 = size w from f] at q
  have eq : w=snoc v x := a.unique q
  exact ⟨v,x,eq,(S0 m).good_of_snoc z (eq ▸ g),u.nosep b,
    g.2 _ _ (u.segment b k a iw)⟩

theorem member_form (g : holds w) (l : has w x) : Formed x :=
  let ⟨_,h⟩ := l; (g.2 _ _ h).1

theorem conclusion (g : proves w x) : has w x :=
  (S0 m).accept_member _ g

theorem snoc_le (l : size (snoc w x) ≤ i) : size w < i ∧ size x < i := by
  rw [snoc_len] at l
  exact ⟨by counting [nn (size x)],by counting [nn (size w)]⟩

theorem no_members (m : Engine) [Engine.Wide m] (a : T m) : ¬has (nil m) a :=
  fun ⟨_,s⟩ => (S0 m).no_segment_empty s

end
end Rank.Warp

