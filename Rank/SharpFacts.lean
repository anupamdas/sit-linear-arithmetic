import Rank.TermFacts

/-!
# Short ordinary S proofs for the signs of all fixed sharply bounded formulas
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {ρ : Val m.X} {α : Formula} {c : Term} {l : ℕ}


omit [Engine.Wide m] in
theorem assigned {D : Type} (τ : m.X → D) (i : ℕ) (x : m.X) :
    τ ∘ set ρ i x = set (τ ∘ ρ) i (τ x) := by
  funext j
  by_cases e : j=i
  · simp [e]
  simp [set_other e]

theorem Can.sharp (h : Large s) (a : Inside s ρ) (b : Blocks.OnlyLengths α) :
    Can s (fun d τ => d.O.sat (τ ∘ ρ) α ↔ m.R.sat ρ α) := by
  induction α generalizing ρ with
  | all | ex => contradiction
  | eq t r =>
    apply Can.both h ((Can.eval h a t).join h (Can.eval h a r))
      (Can.same h (a.eval h t) (a.eval h r))
    rintro d τ ⟨e,f⟩ g
    rw [Ops.sat,← e,← f]
    exact g
  | le t r =>
    apply Can.both h ((Can.eval h a t).join h (Can.eval h a r))
      (Can.order h (a.eval h t) (a.eval h r))
    rintro d τ ⟨e,f⟩ g
    rw [Ops.sat,← e,← f]
    exact g
  | neg _ ih => exact (ih a b).map fun _ _ x => not_congr x
  | imp _ _ u v => exact Can.both h (u a b.1) (v a b.2) fun _ _ => imp_congr
  | iff _ _ u v => exact Can.both h (u a b.1) (v a b.2) fun _ _ => iff_congr
  | ball i t r ih | bex i t r ih =>
    obtain ⟨l,u,g⟩ := b
    obtain ⟨c,rfl⟩ : ∃ c, t = .len c := by cases t <;> simp_all [Term.sharp]
    have k : Tiny s (m.R.eval ρ (.len c)) := a.eval h c
    have v := compiled a (only_bounded g) i
    have j (x : m.X) (hx : x ≤ m.R.eval ρ (.len c)) :
        Can s (fun d τ => d.O.sat (set (τ ∘ ρ) i (τ x)) r ↔ m.R.sat (set ρ i x) r) :=
      (ih (a.update (k.fits.mono hx) i) g).map fun _ _ f => by rwa [assigned] at f
    first
    | refine Can.both h (Can.eval h a (.len c)) (Can.universal h k v j) ?_
      intro d τ e f
      simp only [Ops.sat,Ops.eval_set _ _ _ _ _ l,← e]
      exact f
    | refine Can.both h (Can.eval h a (.len c)) (Can.existential h k v j) ?_
      intro d τ e f
      simp only [Ops.sat,Ops.eval_set _ _ _ _ _ l,← e]
      exact f


end
end Rank.Gap

