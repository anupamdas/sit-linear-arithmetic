import Rank.Evidence

/-!
# Replay in the ambient model with any nonstandard allowance
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


def Large (x : m.X) := ∀ i : ℕ, (i:m.X) < x

namespace Job
variable {c : m.X}

theorem Funded.small (h : D.Funded w) (e : Large c) :
    D.fee w ≤ c*D.unit ∧ D.LinesNear c w := by
  obtain ⟨⟨k,l⟩,j,t⟩ := h
  exact ⟨l.trans (mul_le_mul_of_nonneg_right (e k).le (nn _)),t.mono (e j).le⟩

theorem Added.limit (z : D.Added v w) (e : Large c) (f : holds v)
    (g : D.LinesNear c v) : D.fee w ≤ D.fee v+c*D.unit ∧ D.LinesNear c w := by
  obtain ⟨t,h,k⟩ := z.extra
  obtain ⟨l,b⟩ := k.small e
  rw [h]
  exact ⟨by rw [D.fee_cat]; exact add_le_add_left l _, g.append b f.1⟩

theorem Can.empty (D : Job m) (c : m.X) : D.Can c (nil m) :=
  ⟨nil m,by rw [D.fee_nil]; exact nn _, (S0 m).good_empty,
    fun _ t => (no_members _ _ t).elim,fun _ t => (no_members _ _ t).elim⟩

theorem replay (r : Room D.p) (e : Large c) (g : holds w) (l : size w ≤ D.n) : D.Can c w := by
  refine (D.can_induction c).strong (n := D.n) ?_ w l g
  intro i hi ih t a h
  by_cases b : t = nil m
  · subst t; exact Can.empty _ _
  obtain ⟨v,x,rfl,f,k,p⟩ := previous_line h b
  obtain ⟨w1,w2⟩ := snoc_le a
  obtain ⟨u,y,d,mapped,z⟩ := ih _ w1 v le_rfl f
  obtain ⟨q,ext,s⟩ := pay_line r mapped f d (w1.le.trans hi) (w2.le.trans hi) p
  obtain ⟨len,near⟩ := ext.limit e d z
  refine ⟨q,?_,ext.good,mapped.step f k ext s,near⟩
  have t : size v+1 ≤ size (snoc v x) := step (snoc_le (x := x) (w := v) le_rfl).1
  have u1 := mul_le_mul_of_nonneg_right t (nn (c*D.unit))
  rw [add_mul,one_mul] at u1
  exact len.trans ((add_le_add_right y _).trans u1)

end Job

end
end Rank.Warp

