import Rank.SharpFacts

/-!
# Numerical proofs for the literal proof checker and its actual auxiliary quantifiers
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {ρ : Val m.X} {α : Formula} {c : Term} {l : ℕ}


theorem Can.tapes (h : Large s) (a : Inside s ρ) (b : Blocks.OnlyLengths α)
    (r : m.R.sat ρ (Blocks.aux α l)) :
    Can s (fun d τ => d.O.sat (τ ∘ ρ) (Blocks.aux α l)) := by
  induction l generalizing ρ with
  | zero => exact (Can.sharp h a b).map fun _ _ t => t.mpr r
  | succ j ih =>
    obtain ⟨v,e,g⟩ := r
    rw [Blocks.cap_shift] at e
    have k := a.eval h Blocks.tapeCap
    apply Can.both h ((Can.le h k e).join h (Can.eval h a Blocks.tapeCap))
      (ih (a.update (k.mono e) _) g)
    rintro d τ ⟨u,w⟩ z
    rw [assigned] at z
    refine ⟨τ v,?_,z⟩
    rw [Blocks.cap_shift,← w]
    exact u

theorem Can.scheme (h : Large s) (a : Fits s x) (b : Fits s y)
    (S : Blocks.Scheme) (r : m.R.sat (Blocks.pair x y) S.formula) :
    Can s (fun d τ => d.O.sat (Blocks.pair (τ x) (τ y)) S.formula) := by
  have f : Inside s (Blocks.pair x y) := by
    intro i
    unfold Blocks.pair
    split
    · exact a
    exact b
  exact (Can.tapes h f S.sharp r).map fun _ _ e => by rwa [Blocks.pair_map] at e

theorem Can.parser (h : Large s) (a : Fits s x) (b : Fits s y)
    (r : m.R.sat (Blocks.pair x y) (functional .pind)) :
    Can s (fun d τ => d.O.sat (Blocks.pair (τ x) (τ y)) (functional .pind)) :=
  Can.scheme h a b _ r


end
end Rank.Gap

