import Rank.Exclude
import Blocks.Interface

/-!
# Assembling the sparse countermodel from ambient data

The data are about one ambient model. No gap, restriction, extra
inference rule or membership test is built into the checking formula.
The construction of these data in elementary arithmetic is separate.
-/

namespace Rank
open SIT SIT.FragBuss SIT.Semantics Blocks
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P F : List Fm} {R : Ops D}
  {s : Scheme} {t : Graph.Test} {V : Face A R} {N u : K}
  {U : Alphabet K} {Γ : Fm → Prop}

structure Data (V : Face A R) (G : Grid A) (P F : List Fm)
    (N u : K) (U : Alphabet K) (s : Scheme) : Prop where
  gap : Gap U P F u
  layout : Layout V s U N
  sizes : Threshold G N u
  aligned : ∃ L : Atlas G P, ∀ a ∈ P, V.Positive L s a

theorem separate (d : Data V G P F N u U s) (e : Reads s.formula t.check)
    (out : ∀ a ∈ F, a ∉ P) :
    RelModels (V.domain G).ops.graphs ∧
      (∀ a ∈ P, (V.domain G).ops.graphs.Valid (Blocks.B t a)) ∧
      (∀ a ∈ F, (V.domain G).ops.graphs.Valid (Form.neg (Blocks.B t a))) := by
  obtain ⟨L,h⟩ := d.aligned
  exact ⟨V.printed_model G,fun a ha => Face.positive e (h a ha),
    fun a ha => exclude d.layout L d.sizes d.gap ha (out a ha) e⟩

def Supply (s : Scheme) (Γ : Fm → Prop) :=
  ∀ P F : List Fm, (∀ a ∈ P, Γ a) → (∀ a ∈ F, ¬Γ a) →
    ∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
    ∃ (A : Binary K) (D : Type) (R : Ops D) (V : Face A R) (G : Grid A)
      (N u : K) (U : Alphabet K), Data V G P F N u U s

theorem Supply.finite (g : Supply s Γ) (r : Reads s.formula t.check) :
    FiniteSeparation (Blocks.B t) Γ := by
  intro P F p f
  obtain ⟨K,h1,h2,h3,A,D,R,V,G,N,u,U,d⟩ := g P F p f
  exact ⟨_,inferInstance,_,separate d r (fun a ha hp => f a ha (p a hp))⟩

theorem matched (g : Supply s truth) (r : Reads s.formula t.check)
    (std : Calibrated s.formula S) (m : ModelMP s.formula)
    (rep : ModelReplay s.formula t (Blocks.g t)) :
    (∀ i, Proves (T i) (sit (Blocks.B t))) ∧ ¬Proves S (sit (Blocks.B t)) :=
  match_S std r s.bounded m rep (g.finite r)

theorem standard_traces (g : ∀ Δ, Closed Δ → Supply s Δ) (r : Reads s.formula t.check)
    (std : Calibrated s.formula S) (m : ModelMP s.formula) (u : ModelGen s.formula) :
    (∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧ IsTrace M (Blocks.B t) Γ) ↔
      Closed Γ :=
  trace_iff (B_wf t) (laws std r s.bounded m u) (fun Δ c => (g Δ c).finite r)

theorem counter (g : ∀ Δ, Closed Δ → Supply s Δ) (r : Reads s.formula t.check)
    (std : Calibrated s.formula S) :
    ∃ (D : Type) (_ : Nonempty D) (M : Str D), RelModels M ∧
      M.Valid (Con (Blocks.B t)) ∧ M.Valid (Blocks.B t (Con (Blocks.B t))) ∧
      M.Valid (Form.neg (Blocks.B t (Blocks.B t (Con (Blocks.B t))))) :=
  countermodel (std.correct r) (fun Δ c => (g Δ c).finite r)

end Rank

