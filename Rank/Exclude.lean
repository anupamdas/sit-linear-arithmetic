import Rank.Placement
import Rank.Deletion

/-!
# From the ordinary ambient gap to exclusion of supplied proofs

Layout and truncation of an ambient word are separated from the
assumption about short ordinary proofs. Layout has no premise referring
to the sparse domain, its scales, its keys or its allowed conclusions.
-/

namespace Rank
open SIT SIT.FragBuss SIT.Semantics
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P F : List Fm} {R : Ops D}
  {s : Blocks.Scheme} {t : Graph.Test} {V : Face A R} {N u : K}
  {L : Atlas G P} {U : Alphabet K} {a : Fm}

def Gap (U : Alphabet K) (P F : List Fm) (u : K) :=
  ∀ a ∈ F, ∀ v m, U.Ordinary P v m ((Words.code a):K) → ¬ Modest u m

def Layout (V : Face A R) (s : Blocks.Scheme) (U : Alphabet K) (N : K) :=
  ∀ (a : Fm) p σ, s.Checks R p (V.standard a) σ →
    ∃ Q : Partition A, ∃ r : Reading V Q,
      Q.total ≤ V.val (R.len p) ∧ (∃ i, σ i = r.mask) ∧ (∃ i, σ i = r.dict) ∧
      (∃ i, σ i = r.page) ∧ U.Checks Q (V.val p) ((Words.code a):K) ∧
      (∃ d, Ceiling Q N d) ∧
      ∃ f v, Alphabet.Erase Q N f ∧ U.Copy Q N f (V.val p) v

theorem extraction (T : Layout V s U N) (L : Atlas G P) (q : Threshold G N u)
    (outside : a ∉ P) (b : Blocks.Reads s.formula t.check)
    {ρ : Val (V.domain G).El}
    (w : (V.domain G).ops.graphs.sat ρ (Blocks.B t a)) :
    ∃ v m, U.Ordinary P v m ((Words.code a):K) ∧ Modest u m := by
  obtain ⟨p,σ,h,j,k⟩ := ((V.domain G).box_iff V.theory.toBasic
    (V.printed_length G) (V.lengths G) b _ _).mp w
  obtain ⟨Q,r,size,⟨i,hi⟩,⟨m,hm⟩,⟨l,hl⟩,e,⟨d,c⟩,f,v,y,u⟩ := T a p σ k
  have live : Present G r :=
    ⟨(Face.present.length (V := V) (G := G) h).mono size,
      hi ▸ j i,hm ▸ j m,hl ▸ j l⟩
  obtain ⟨ex,cost⟩ := live.remainder L q c y.toTally
  refine ⟨v,_,Alphabet.deletion e u y ex ?_,cost⟩
  rintro ⟨a',ha,eq⟩
  have g : a = a' := Words.code_inj (Nat.cast_injective eq)
  exact outside (g.symm ▸ ha)

theorem exclude (T : Layout V s U N) (L : Atlas G P) (q : Threshold G N u)
    (gap : Gap U P F u) (ha : a ∈ F) (outside : a ∉ P)
    (b : Blocks.Reads s.formula t.check) :
    (V.domain G).ops.graphs.Valid (Form.neg (Blocks.B t a)) := by
  intro ρ w
  obtain ⟨v,m,e,f⟩ := extraction T L q outside b (ρ := ρ) w
  exact gap a ha v m e f

end Rank

