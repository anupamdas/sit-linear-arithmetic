import Rank.SumFacts

/-!
# Products, order and division by two
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {F G : m.X → Fact m} {r' t' g : m.X → m.X}


theorem Can.mul (h : Large s) (f : Fits s x) (g : Fits s y) :
    Can s (fun _ τ => τ (x*y)=τ x*τ y) := by
  have id' := identity s
  apply Can.bits h f (Sentence.mul id' (.fixed g) (id'.mul (.fixed g)))
  · refine (Can.zero h).map ?_
    intro d τ e
    simp [e]
  intro i l _
  change Can s (fun d τ => τ (m.R.half i*y)=τ (m.R.half i)*τ y → τ (i*y)=τ i*τ y)
  have u := f.mono ((hle i).trans l)
  obtain ⟨a,t⟩ : ∃ a, m.R.half i = a := ⟨_,rfl⟩
  have z := hfloor i
  rw [t] at u z ⊢
  have v := u.mul g
  rcases (show i=2*a ∨ i=2*a+1 from by
    rcases z.1.eq_or_lt with r | r
    · exact .inl r.symm
    exact .inr (le_antisymm z.2 (step r))) with rfl | rfl
  · refine Can.both h (Can.even h u) (Can.even h v) ?_
    intro d τ e t b
    rw [mul_assoc,t,b,e,mul_assoc]
  refine Can.both h ((Can.odd h u).join h (Can.even h v)) (Can.add h ((fit_two h).mul v) g) ?_
  rintro d τ ⟨e,t⟩ r b
  rw [add_mul,one_mul,mul_assoc,r,t,b,e,add_mul,one_mul,mul_assoc]

theorem Can.le (h : Large s) (g : Fits s y) (a : x ≤ y) :
    Can s (fun _ τ => τ x ≤ τ y) := by
  obtain ⟨z,rfl⟩ := diff a
  exact (Can.add h (g.mono a) (g.mono le_add_self)).map fun _ _ e =>
    e.symm ▸ le_self_add

theorem Can.lt (h : Large s) (g : Fits s y) (a : x < y) :
    Can s (fun _ τ => τ x < τ y) := by
  apply Can.both h (Can.le h g (step a)) (Can.succ h (g.mono a.le))
  intro d τ e f
  rw [f] at e
  exact lt_of_lt_of_le (lt_add_one _) e

theorem Can.half (h : Large s) (f : Fits s x) :
    Can s (fun d τ => τ (m.R.half x)=d.O.half (τ x)) := by
  have a := f.mono (hle _)
  have b := (m.basic.half_iff _ x).mp rfl
  change m.R.half x + m.R.half x = x ∨ m.R.half x + m.R.half x + 1 = x at b
  rw [← two_mul] at b
  apply Can.both h (Can.even h a) (Can.odd h a)
  intro d τ e t
  apply (d.h.half_iff ..).mpr
  rw [two_mul (τ _)] at e t
  rcases b with p | p
  · exact .inl (e.symm.trans (congrArg τ p))
  · exact .inr (t.symm.trans (congrArg τ p))


end
end Rank.Gap

