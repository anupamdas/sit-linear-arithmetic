import Rank.LeastBudget

/-!
# From an ordinary internal refutation to a sparse proof of any fixed formula
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Job

theorem total_bound (D : Job m) (i j : ℕ) :
    D.n*((i:m.X)*D.unit)+(j:m.X)*D.unit ≤ D.r*D.n^3 := by
  have a : 1 ≤ D.n := by simpa using (D.tall 1).le
  have b : (i:m.X)+(j:m.X) ≤ D.n := by
    rw [← Nat.cast_add]; exact (D.tall _).le
  calc
    _ ≤ D.n*((i:m.X)*D.unit)+D.n*((j:m.X)*D.unit) :=
      add_le_add_left (le_mul_of_one_le_left (nn _) a) _
    _ = D.r*((i:m.X)+(j:m.X))*D.n^2 := by unfold unit; ring
    _ ≤ D.r*D.n*D.n^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b (nn _)) (nn _)
    _ = D.r*D.n^3 := by ring

theorem produce {D : Job m} (g : Room D.p) (e : refutes w) (l : size w ≤ D.n) (A : Fm) :
    ∃ (u : T m) (k : ℕ), proves u (std m A) ∧ D.fee u ≤ D.r*D.n^3 ∧
      D.LinesNear (k:m.X) u := by
  obtain ⟨i,v,b,d,t,q⟩ := affordable g e.1 l
  have a := t _ (conclusion e)
  change has v (D.p.U (std m Form.bot)) at a
  rw [D.p.fixed g.ender] at a
  obtain ⟨y,h,z⟩ := (D.explosive A).add d
  obtain ⟨s,c⟩ := h.mp (D.fixed A) z (h.keep a)
  obtain ⟨r,f,⟨⟨j,x⟩,k,u⟩⟩ := s.extra
  refine ⟨_,i+k,c,?_,?_⟩
  · rw [f,fee_cat]
    exact (add_le_add (b.trans (mul_le_mul_of_nonneg_right l (nn _))) x).trans (D.total_bound i j)
  rw [f,Nat.cast_add]
  exact (q.mono le_self_add).append (u.mono le_add_self) d.1

end Job

/-- The part of the theorem needed before adding page-alignment fillers. -/
theorem translated (e : refutes w) (g : Large r) (A : Fm) :
    ∃ (u : T m) (k : ℕ), proves u (std m A) ∧
      size u + r*bars u ≤ r*size w^3 ∧
      ∀ x, has u x → Band r (k:m.X) x := by
  obtain ⟨p,rfl,h⟩ := room_exists r g
  exact Job.produce (D := ⟨p,size w,unbounded e⟩) h e le_rfl A

end
end Rank.Warp

