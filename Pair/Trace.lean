import Pair.Independence

/-!
# The whole-word countermodel already satisfies every standard D3 instance

The checker F still refers to the original S. We permit additional
premises in a derivation outside the boxes. They do not enter F.
-/
namespace Rank.PairScan
open SIT SIT.Form SIT.Semantics SIT.Replay Blocks Blocks.Parser
noncomputable section

abbrev F := Flat.box .pind

def Extra (a : Fm) :=
  (∃ b, a = Blocks.d3 F b) ∨ (∃ j b, a = imp (F b) (F (all j b)))

private theorem never_all_bot (i : ℕ) (b : Fm) : all i b ≠ bot := by
  intro e
  cases e

private theorem never_box_bot (t : Graph.Test) (a : Fm) : B t a ≠ bot :=
  never_all_bot 2 (imp (Numeral.num 2 (Words.code a)) (ex 3 t.check))

private theorem never_con_bot (t : Graph.Test) : Blocks.Con (B t) ≠ bot := by
  have n (a : Fm) : neg (all 2 a) ≠ bot := by intro e; cases e
  exact n (imp (Numeral.num 2 (Words.code bot)) (ex 3 t.check))

theorem trace_with_d3 :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
      M.Valid (Flat.consistency .pind) ∧ M.Valid (F (Flat.consistency .pind)) ∧
      ∀ a, Extra a → M.Valid a := by
  obtain ⟨D,b,M,h,g⟩ := Face.flat_trace
  refine ⟨D,b,M,h,fun σ p => (g bot σ).mp p rfl,?_,?_⟩
  · exact fun σ => (g (Flat.consistency .pind) σ).mpr (never_con_bot (Flat.printed .pind))
  rintro a (⟨c,rfl⟩|⟨j,c,rfl⟩) σ
  · exact fun _ => (g (F c) σ).mpr (never_box_bot (Flat.printed .pind) c)
  · exact fun _ => (g (all j c) σ).mpr (never_all_bot j c)

theorem sound_with_premises {D : Type} {M : Str D} (h : RelModels M)
    {Γ l : List Fm} (q : M.Models Γ) (d : Derivation S Γ l) : M.Models l := by
  induction d with
  | nil => intro _ ha; cases ha
  | @snoc u a _ step ih =>
    have prev : M.Models (Γ ++ u) := by
      intro c hc
      exact (List.mem_append.mp hc).elim (q c) (ih c)
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact ih z hm
    cases List.mem_singleton.mp hm
    cases step with
    | ax ha => exact valid_ax h ha
    | mp ha hi => exact fun σ => prev _ hi σ (prev _ ha σ)
    | gen i ha => exact fun σ v => prev _ ha (set σ i v)

theorem counter_with_premises {D : Type} (x : D) {M : Str D} (h : RelModels M)
    {Γ : List Fm} (q : M.Models Γ) {a b : Fm} (c : M.Valid a) (v : M.Valid b) :
    ¬ ∃ p, Derivation S Γ (p ++ [imp a (neg b)]) := by
  rintro ⟨p,hp⟩
  let σ : Val D := fun _ => x
  have g : M.Valid (imp a (neg b)) := sound_with_premises h q hp _ (by simp)
  exact g σ (c σ) (v σ)

/-- No finite use of positive introspection and boxed generalization
as additional premises suffices for SIT about this fixed S-checker. -/
theorem lower_with_d3 {Γ : List Fm} (ok : ∀ a ∈ Γ, Extra a) :
    ¬ ∃ p, Derivation S Γ (p ++ [Flat.goal .pind]) := by
  obtain ⟨D,⟨x⟩,M,h,c,b,v⟩ := trace_with_d3
  have q : M.Models Γ := fun a k => v _ (ok a k)
  exact counter_with_premises x h q c b

end
end Rank.PairScan
