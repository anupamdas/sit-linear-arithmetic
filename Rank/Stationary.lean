import Rank.RadiusBound

/-!
# The translation fixes every word below the reserved cutoff
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Plan
variable (p : Plan m)

theorem fits (h : size x ≤ p.K) : Band p.r p.C x :=
  .length _ (h.trans (le_trans (le_self_add : p.K ≤ p.K+1)
    (show p.slack ≤ p.C by counting [p.wide,p.floor])))

theorem short_name (a : x.isName) (e : size x ≤ p.K) : p.rename x=x := by
  obtain ⟨i,rfl⟩ := var_index a
  rw [var_size] at e
  rw [p.rename_var,increase,if_pos (le_self_add.trans e)]

theorem short_atom (a : Atomic x) (e : size x ≤ p.K) : p.U x=x := by
  cases a with
  | zero t =>
    rw [cat] at e
    rw [p.U_zero t,p.short_name t (le_add_self.trans e)]
  | two q s t =>
    rw [cat,cat] at e
    rw [p.U_two q s t,p.short_name s (le_self_add.trans (le_add_self.trans e)),
      p.short_name t (le_add_self.trans (le_add_self.trans e))]
  | three q s t u =>
    rw [cat,cat,cat] at e
    rw [p.U_three q s t u,p.short_name s (le_self_add.trans (le_add_self.trans e)),
      p.short_name t (le_self_add.trans (le_add_self.trans (le_add_self.trans e))),
      p.short_name u (le_add_self.trans (le_add_self.trans (le_add_self.trans e)))]

theorem short_eq (a : Formed x) (e : size x ≤ p.K) : p.U x=x := by
  have t := WD.text (Part.id m).term
  refine form_induction (P := fun y => size y ≤ p.K → p.U y=y)
    ((t.size.le (.const p.K)).imp ((p.U_elem t).eq t))
    (fun h => p.short_atom h) ?_ ?_ ?_ ?_ ?_ a e
  · intro u h i l
    have b := p.fits l
    rw [ng,cat] at l
    rw [ng,p.U_neg h,i (le_add_self.trans l)]
    exact p.small_unary b
  · intro u v g h i j l
    have b := p.fits l
    rw [im,cat,cat] at l
    rw [im,p.U_imp g h,i (le_self_add.trans (le_add_self.trans l)),
      j (le_add_self.trans (le_add_self.trans l))]
    exact p.small_pair b
  · intro u v g h i j l
    have b := p.fits l
    rw [bi,cat,cat] at l
    rw [bi,p.U_iff g h,i (le_self_add.trans (le_add_self.trans l)),
      j (le_add_self.trans (le_add_self.trans l))]
    exact p.small_pair b
  · intro u v g h i l
    have b := p.fits l
    rw [al,cat,cat] at l
    rw [al,p.U_all g h,p.short_name g (le_self_add.trans (le_add_self.trans l)),
      i (le_add_self.trans (le_add_self.trans l))]
    exact p.small_unary b
  · intro u v z s t h i l
    have b := p.fits l
    rw [bd,cat,cat,cat] at l
    rw [bd,p.U_bd s t h,p.short_name s (le_self_add.trans (le_add_self.trans l)),
      p.short_name t (le_self_add.trans (le_add_self.trans (le_add_self.trans l))),
      i (le_add_self.trans (le_add_self.trans (le_add_self.trans l)))]
    exact p.small_unary b

theorem fixed (b : (word A).length ≤ p.keep) : p.U (std m A) = std m A :=
  p.short_eq (Sharp.Grammar.tallies.form_word _) (by rw [std,sw]; exact Nat.cast_le.mpr b)

end Plan

end
end Rank.Warp

