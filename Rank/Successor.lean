import Rank.ArithmeticRows

/-!
# Binary arithmetic on the selected singletons
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {F G : m.X → Fact m} {r' t' g : m.X → m.X}


omit [Engine.Wide m] in
theorem htwo (i : m.X) : m.R.half (2*i) = i :=
  Eq.symm <| (m.basic.half_iff ..).mpr (.inl (two_mul _).symm)

omit [Engine.Wide m] in
theorem htwo_one (i : m.X) : m.R.half (2*i+1) = i :=
  Eq.symm <| (m.basic.half_iff ..).mpr (.inr (congrArg (· + 1) (two_mul i).symm))

omit [Engine.Wide m] in
theorem fit_two (h : Large s) : Fits s 2 :=
  (show Tiny s 2 by simpa only [Nat.cast_ofNat] using tiny_nat h 2).fits

theorem Fits.next (x : Fits s i) (h : Large s) : Fits s (i+1) :=
  x.add (tiny_one h).fits h

theorem Can.even (h : Large s) (p : Fits s x) : Can s (fun _ τ => τ (2*x) = 2*τ x) := by
  by_cases e : x=0
  · subst x
    rw [mul_zero]
    exact (Can.zero h).map fun _ _ z => by rw [z,mul_zero]
  have b := Can.digit h ((fit_two h).mul p) (mul_ne_zero two_ne_zero e)
  have d : Gap.digit (2*x) = false := by simp [Gap.digit,htwo]
  exact b.map fun _ τ a => by
    rw [d,htwo] at a
    rw [two_mul (τ x)]
    exact a

theorem Can.odd (h : Large s) (p : Fits s x) :
    Can s (fun _ τ => τ (2*x+1) = 2*τ x+1) := by
  have b := Can.digit h (((fit_two h).mul p).next h) (ne_of_gt (pos_iff.mpr le_add_self))
  have d : Gap.digit (2*x+1) = true := by
    rw [Gap.digit,decide_eq_true_eq,htwo_one]
    exact (lt_add_one _).ne'
  exact b.map fun _ τ a => by
    rw [d,htwo_one] at a
    rw [two_mul (τ x)]
    exact a

theorem Can.one (h : Large s) : Can s (fun _ τ => τ 1 = 1) := by
  apply Can.both h (Can.zero h) (Can.odd h (tiny_zero _).fits)
  intro d τ e f
  rwa [mul_zero,zero_add,e,mul_zero,zero_add] at f

theorem Can.succ (h : Large s) (p : Fits s x) :
    Can s (fun _ τ => τ (x+1) = τ x+1) := by
  have id' := identity s
  apply Can.bits h p (Sentence.succ id' (id'.add (.fixed (tiny_one h).fits) h))
  · apply Can.both h (Can.zero h) (Can.one h)
    intro d τ e f
    rw [id,zero_add,e,zero_add,f]
  intro i l _
  change Can s (fun d τ => τ (m.R.half i+1)=τ (m.R.half i)+1 → τ (i+1)=τ i+1)
  have g := p.mono ((hle i).trans l)
  obtain ⟨a,t⟩ : ∃ a, m.R.half i = a := ⟨_,rfl⟩
  have z := hfloor i
  rw [t] at g z ⊢
  rcases (show i=2*a ∨ i=2*a+1 from by
    rcases z.1.eq_or_lt with r | r
    · exact .inl r.symm
    exact .inr (le_antisymm z.2 (step r))) with rfl | rfl
  · refine Can.both h (Can.even h g) (Can.odd h g) ?_
    intro d τ e f _
    rw [f,e]
  refine Can.both h (Can.odd h g) (Can.even h (g.next h)) ?_
  intro d τ e f gh
  rw [show 2*a+1+1=2*(a+1) by ring,f,gh,e]
  ring


end
end Rank.Gap

