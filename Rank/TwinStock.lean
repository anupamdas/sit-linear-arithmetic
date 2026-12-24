import Rank.SegmentedLogic
import Rank.IncludeFlat
/-! # Two simultaneous finite certificates with a common diagonal scale -/
namespace Rank.Joint

open SIT SIT.Semantics SIT.Form Blocks Blocks.Parser
open Rank.Gap Rank.Gap.Check
open Rank.Segmented (D)
noncomputable section

open Engine Warp Print

theorem twin {P Q : Signal} (p : Certified P) (h : SourceStock P)
    (q : Certified Q) (g : SourceStock Q) :
    ∃ (m : Engine) (_ : Engine.Wide m) (s : m.X), Warp.Large s ∧
      (∃ w : Warp.T m, Gap.Tiny s (size w) ∧ refutes w) ∧ Stock P s ∧ Stock Q s := by
  have v := (freight_accept p Ultra.large (freight_ultra p h)).join Ultra.large
    (freight_accept q Ultra.large (freight_ultra q g))
  obtain ⟨d,r,l,⟨c,e⟩,w⟩ := win
    (U := fun d x => freight P (outer d) x ∧ freight Q (outer d) x)
    ((freightReads p (singleIndex 5)).conj (freightReads q (singleIndex 5))) Ultra.large Ultra.clean v
  exact ⟨base d,baseWide d,r,l,w,stockOfFreight ((freight_absolute p d r).mpr c),
    stockOfFreight ((freight_absolute q d r).mpr e)⟩

theorem standard_closed : Closed (Proves S) := Print.correct.closed standard_models Engine.laws

theorem twice {Γ : Fm → Prop} (d : Closed Γ) (ps fs gs : List Fm)
    (p : ∀ a ∈ ps, Γ a) (f : ∀ a ∈ fs, ¬Γ a) (g : ∀ a ∈ gs, ¬Proves S a) :
    ∃ (m : Engine) (_ : Engine.Wide m) (s : m.X), Warp.Large s ∧
      (∃ w : Warp.T m, Gap.Tiny s (size w) ∧ refutes w) ∧
      (∀ (K : ℕ) (a : Fm), a ∈ fs → ∀ w : Warp.T m,
        From (halfRating (level m)) ps w (Warp.std m a) → ¬size w ≤ (K:m.X)*s) ∧
      (∀ (K : ℕ) (a : Fm), a ∈ gs → ∀ w : Warp.T m,
        From (halfRating (level m)) [] w (Warp.std m a) → ¬size w ≤ (K:m.X)*s) := by
  obtain ⟨m,wide,s,l,r,u,v⟩ := twin (specCertified ps fs) (standard_spec d ps fs p f)
    (specCertified [] gs) (standard_spec standard_closed [] gs (by simp) g)
  exact ⟨m,wide,s,l,r,no_short_from l (prepare l u) accepts_spec,
    no_short_from l (prepare l v) accepts_spec⟩

end
end Rank.Joint

