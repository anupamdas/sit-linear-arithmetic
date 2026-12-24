import Rank.CheckRun

/-!
# Positive verification and initial-segment transfer of the exact same proof predicate
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


def provesAt (x y : m.X) := m.R.sat (Blocks.pair x y) (functional .pind)

theorem readsAt (i j : ℕ) (a : 5 ≤ i) (b : 5 ≤ j) :
    FormulaFor (fun d σ => provesAt (m := outer d) (σ i) (σ j)) := by
  let E (n : ℕ) := if n = 0 then i else j
  have w : FragPresentation.Below (i+j+1) E := by
    refine ⟨by omega,?_⟩
    intro n
    unfold E FragPresentation.active
    split <;> constructor <;> omega
  obtain ⟨A,_,q,_,v⟩ := Blocks.Compiler.compile FragU.cleanLength (fun m => m.hl) _
    (bounded .pind) w
  refine ⟨_,q,fun d σ => (v d.toWorld σ).trans ?_⟩
  have e : σ ∘ E = Blocks.pair (σ i) (σ j) := by
    funext l
    by_cases r : l=0 <;> simp [E,Blocks.pair,r]
  dsimp only
  rw [e]
  rfl

theorem down_parser (d : Outside) (x y : (base d).X) :
    provesAt x y ↔ provesAt (up d x) (up d y) := by
  have a := d.intersection.bounded d.initial (bounded .pind) (Blocks.pair x y)
  rw [d.intersection.pair] at a
  exact a

theorem Value.provesAt (a : Value Γ f) (b : Value Γ g) :
    Positive Γ (fun m x => Check.provesAt (f m x) (g m x)) where
  defines e := Produces.inspect (H := fun d => Check.provesAt (m := outer d))
    a.graph b.graph readsAt e
  absolute d x := by rw [down_parser,a.restrict,b.restrict]
  accept h e t :=
    Can.both h (Can.parser h (a.fits h e) (b.fits h e) t) ((a.quote h e).join h (b.quote h e))
      fun _ _ v p => by rw [← p.1,← p.2]; exact v


end
end Rank.Gap.Check

