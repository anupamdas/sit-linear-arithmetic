import Pair.Directory
import Rank.Split

/-! # Two separations in the very same language and Hilbert presentation -/
namespace Rank.PairScan
open SIT SIT.Form SIT.Semantics Blocks Blocks.Parser
noncomputable section

/-- The box in both occurrences is that of S in both conjuncts. -/
theorem fixed_separation (i : ℕ) :
    Proves (T i) (Flat.goal .pind) ∧ ¬Proves S (Flat.goal .pind) :=
  ⟨Whole.T_on_S i,Face.whole_lower⟩

/-- On any structure, checking every input the same way suffices
for comparing boxes. No assumption on the numeral predicate is needed. -/
theorem box_imp_of_test {D : Type} {M : Str D} {t u : Graph.Test} {σ : Val D}
    (h : M.sat σ (all 3 (all 2 (imp t.check u.check)))) (a : Fm)
    (b : M.sat σ (B t a)) : M.sat σ (B u a) := by
  change M.sat σ (all 2 (imp (Numeral.num 2 (Words.code a)) (ex 3 t.check))) at b
  change M.sat σ (all 2 (imp (Numeral.num 2 (Words.code a)) (ex 3 u.check)))
  simp only [Str.sat,Str.sat_ex] at b ⊢
  intro c hc
  obtain ⟨p,hp⟩ := b c hc
  refine ⟨p,?_⟩
  have eq : set (set σ 3 p) 2 c = set (set σ 2 c) 3 p := by
    funext j
    by_cases hj : j = 2
    · subst j
      rw [set_self, set_other (by decide : 2 ≠ 3),set_self]
    by_cases hj' : j = 3
    · subst j
      rw [set_other (by decide : 3 ≠ 2),set_self,set_self]
    rw [set_other hj,set_other hj',set_other hj',set_other hj]
  have step : M.sat (set (set σ 3 p) 2 c) (imp t.check u.check) := h p c
  rw [eq] at step
  exact step hp

def includes : Fm :=
  all 3 (all 2 (imp (printed .pind).check (Flat.printed .pind).check))

def sameChecks : Fm :=
  all 3 (all 2 (iff (Flat.printed .pind).check (printed .pind).check))

theorem different_model :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧ M.Valid (neg includes) ∧
      M.Valid (neg sameChecks) := by
  obtain ⟨D,b,M,h,c,a⟩ := Face.distinguish
  have f : M.Valid (neg includes) := by
    intro σ g
    exact c σ (box_imp_of_test (t := printed .pind) (u := Flat.printed .pind) g bot (a σ))
  refine ⟨D,b,M,h,f,?_⟩
  intro σ e
  exact f σ (fun p y => (e p y).mpr)

theorem no_comparison : (¬ Proves S includes) ∧ ¬ Proves S sameChecks := by
  obtain ⟨D,⟨d⟩,M,h,g,e⟩ := different_model
  let σ : Val D := fun _ => d
  exact ⟨fun p => g σ (Blocks.sound h p σ),fun p => e σ (Blocks.sound h p σ)⟩

theorem test_separation (i : ℕ) :
    Proves (T i) sameChecks ∧ ¬Proves S sameChecks :=
  ⟨T_compare_pind i,no_comparison.2⟩

end
end Rank.PairScan
