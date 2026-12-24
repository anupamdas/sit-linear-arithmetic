import Rank.SpaceProof

/-!
# A common standard margin for a finite family of target formulas
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


theorem final_ok (a : proves w x) : (S0 m).ok (lab m) w x := by
  obtain ⟨p,b,t,l,e⟩ := a
  have k : (S0 m).segment w t x :=
    ⟨l,b,nil m,e.trans (Sharp.rightId _).symm⟩
  have h : Includes t w := by
    intro v g; rw [e]
    exact (S0 m).member_left ((S0 m).member_left g)
  exact h.ok (p.2 _ _ k)

def Staged (r n : m.X) (k : ℕ) (A : Fm) :=
  (word A).length + 2 ≤ k ∧
  ∃ u : T m, holds u ∧ (S0 m).ok (lab m) u (std m A) ∧
    size u ≤ 3*(r*n^3) ∧ Mult r (size u) ∧ Band r (k:m.X) u

theorem prepare (e : refutes w) (g : Large r) (A : Fm) : ∃ k, Staged r (size w) k A := by
  obtain ⟨p,rfl,h⟩ := room_exists r g
  let D : Job m := ⟨p,size w,unbounded e⟩
  obtain ⟨u,k,b,l,t⟩ := Job.produce (D := D) h e le_rfl A
  obtain ⟨v,y,d,c,j,s⟩ := Job.spacing b.1 t
  refine ⟨(word A).length+2+(2*k+30),Nat.le_add_right _ _,v,d,c.ok (final_ok b),
    y.trans (mul_le_mul_of_nonneg_left l (nn _)),j,s.weaken ?_⟩
  rw [Nat.cast_add,Nat.cast_add _ 30,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  exact le_add_self

theorem Staged.widen {u v : ℕ} (h : Staged r n u A) (a : u ≤ v) : Staged r n v A := by
  obtain ⟨l,w,f,q,b,t,g⟩ := h
  exact ⟨l.trans a,w,f,q,b,t,g.weaken (Nat.cast_le.mpr a)⟩

theorem together (e : refutes w) (g : Large r) (P : List Fm) :
    ∃ k, ∀ A ∈ P, Staged r (size w) k A := by
  induction P with
  | nil => exact ⟨0,by simp⟩
  | cons B P ih =>
    obtain ⟨k,l⟩ := ih
    obtain ⟨i,b⟩ := prepare e g B
    refine ⟨i+k,?_⟩
    intro A h
    rcases List.mem_cons.mp h with rfl|p
    · exact b.widen (Nat.le_add_right _ _)
    exact (l _ p).widen (Nat.le_add_left _ _)


end
end Rank.Warp

