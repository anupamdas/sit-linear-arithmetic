import Rank.ReplayAll

/-!
# A standard margin from elementary minimization, and the last logical bridge
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


omit [Engine.Wide m] in
theorem initial_nat {n : m.X} (e : ¬Large n) : ∃ k : ℕ, (k:m.X)=n := by
  obtain ⟨i,l⟩ := not_forall.mp e
  have r : n < ((i+1:ℕ):m.X) := by
    rw [Nat.cast_add,Nat.cast_one,next_iff]
    exact le_of_not_gt l
  obtain ⟨k,_,g⟩ := little r
  exact ⟨k,g⟩

omit [Engine.Wide m] in
theorem pred_large (e : Large (n+1)) : Large n := by
  intro k
  have h := e (k+1)
  rw [Nat.cast_add,Nat.cast_one,add_lt_add_iff_right] at h
  exact h

/-- Only minimization for elementary formulas is used. -/
theorem underspill {P : m.X → Prop} (d : m.E P) (h : Large n) (g : ∀ i, Large i → P i) :
    ∃ k : ℕ, P (k:m.X) := by
  obtain ⟨j,_,t,s⟩ := d.least (g n h)
  by_cases l : Large j
  · have b : 0 < j := by simpa using l 0
    obtain ⟨v,rfl⟩ := pred b
    exact (s v (lt_add_one _) (g v (pred_large l))).elim
  obtain ⟨k,rfl⟩ := initial_nat l
  exact ⟨k,t⟩

namespace Job
theorem affordable (h : Room D.p) (g : holds w) (l : size w ≤ D.n) :
    ∃ k : ℕ, D.Can (k:m.X) w :=
  underspill (D.can_elem (Part.id m).term (.fixed w)) (n := D.n) D.tall
    (fun _ b => replay h b g l)

theorem literal_bot (m : Engine) [Engine.Wide m] :
    std m Form.bot = ng (al (letter m 0) (refl0 m)) := by
  simp only [std,wordOf,Form.bot,Form.eq,Words.word,atomWord]
  rw [Sharp.MatrixScan.cons_eq (W0 m) .neg,Sharp.MatrixScan.cons_eq (W0 m) .all,
    Sharp.MatrixScan.append_eq (W0 m),Sharp.MatrixScan.cons_eq (W0 m) .eq,
    Sharp.MatrixScan.append_eq (W0 m)]

theorem explosive (D : Job m) (A : Fm) : D.Paid (im (std m Form.bot) (std m A)) := by
  let X : Stmt D := ⟨al (letter m 0) (refl0 m),D.paid_refl.fine.all (D.name 0)⟩
  let Y : Stmt D := ⟨std m A,D.fixed A⟩
  have h : Stmt.Pr X := D.paid_refl.gen (D.name 0)
  rw [literal_bot]
  exact Stmt.mp (Stmt.swap (Stmt.explode X Y)) h

end Job

end
end Rank.Warp

