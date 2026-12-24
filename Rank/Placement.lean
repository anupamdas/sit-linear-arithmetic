import Rank.Source
import Blocks.Supplied

/-!
# Positive witnesses, including the compiled relational test

Placement records facts only about the set bits of the words of the
ambient model. In particular membership in the substructure is a
conclusion here, never an antecedent of a proof checking clause.
-/

namespace Rank
open SIT SIT.Sharp SIT.FragBuss SIT.Semantics
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {R : Ops D}
  {s : Blocks.Scheme} {t : Graph.Test} {V : Face A R}
  {x y : D} {L : Atlas G P}

namespace Face

inductive Placement (V : Face A R) (L : Atlas G P) (x : D) : Prop
 | small (h : Modest G.n (V.val x))
 | regular (len : V.small G (R.len x)) (a r : K) (u : Modest G.L r)
     (loc : ∀ i, Bit R x i → ∃ k, A.Z k ∧ |V.val i-(a+k*G.R)| ≤ r)
 | directory (len : V.small G (R.len x))
     (loc : ∀ i, Bit R x i → ∃ k, A.Z k ∧ 8*(k*G.R) ≤ V.val i ∧
       V.val i < 8*(k*G.R)+(G.L+3))
 | table (len : V.small G (R.len x)) (w : K) (z : A.Z w) (p : 0 ≤ w)
     (loc : ∀ i, Bit R x i → AtSource L w (V.val i))

theorem Placement.inside (e : V.Placement L x) : V.present G x := by
  cases e with
  | small h => exact small.kept h
  | regular f a _ u h => exact shifted_lattice f u a h
  | directory f h => exact Face.directory f h
  | table f _ z p h => exact Face.table L z p f h

noncomputable def standard (V : Face A R) (a : Fm) : D :=
  (Blocks.Ground.canon V.theory.toBasic).emb (Words.code a)

def Positive (V : Face A R) (L : Atlas G P) (s : Blocks.Scheme) (a : Fm) :=
  ∃ p σ, V.Placement L p ∧ (∀ i, V.Placement L (σ i)) ∧
    s.Checks R p (V.standard a) σ

theorem positive {a : Fm} (b : Blocks.Reads s.formula t.check)
    (h : V.Positive L s a) : (V.domain G).ops.graphs.Valid (Blocks.B t a) := by
  obtain ⟨p,σ,e,f,g⟩ := h
  intro τ
  exact ((V.domain G).box_iff V.theory.toBasic (V.printed_length G) (V.lengths G) b a τ).mpr
    ⟨p,σ,e.inside,fun i => (f i).inside,g⟩

end Face
end Rank

