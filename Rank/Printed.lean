import Rank.Submodel

/-!
# The graph of length and the polynomial induction scheme in the domain

This module uses the relational witnesses in Blocks.LengthSupply. In
particular a proof about a different primitive length symbol is not needed.
-/

namespace Rank.Face
open SIT SIT.FragBuss SIT.Sharp Blocks Blocks.Geometric
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {R : Ops D} {V : Face A R} {G : Grid A} {x y j u m : D}

theorem small.geometric_length (h : V.small G j) (w : Along R j m) :
    V.small G (R.len m) := by
  have e : Modest G.n (V.val (R.len j)) :=
    h.mono ((V.order ..).mp (len_le V.theory j))
  have bound := (h.add e).add ((Modest.base G.n).mono G.one_n)
  apply bound.mono
  apply V.bound (A.add (A.add (V.int j) (V.int _)) A.one)
    (by linarith [V.nn j,V.nn (R.len j)])
  intro i b
  obtain ⟨u,s,hs,rfl⟩ := w i b
  rw [V.add]
  linarith [(V.order ..).mp (msp_le V.theory j u),(V.order ..).mp hs]

theorem small.geometric (h : V.small G j) (w : Along R j m) : V.present G m := by
  have a := Grid.Allowed.halves (G := G) (V.nn j) h
  have b := h.length.add ((Modest.base _).mono G.nl)
  apply from_positions (h.geometric_length w) a b
  intro i v
  obtain ⟨u,s,hs,e⟩ := w i v
  refine ⟨_,⟨V.val u,V.int _,V.nn _,rfl⟩,?_⟩
  rw [←e,V.add,V.shift,Binary.part]
  apply abs_le.mpr
  let f := V.val j / A.P (V.val u)
  constructor
  · linarith [(V.order ..).mp hs,A.floor_le f]
  · linarith [A.floor_gt f,V.nn s,V.nn (R.len j)]

variable (V G)

theorem geometric_words : (V.domain G).GeometricWords :=
  fun h w => (present.length h).geometric w

theorem printed_model : RelModels (V.domain G).ops.graphs :=
  (V.domain G).model V.theory (V.lengths G) (V.geometric_words G)

theorem printed_length :
    FragPresentation.Means (V.domain G).ops FragLengthGraph.lengthF :=
  (V.domain G).length_interpretation V.theory (V.geometric_words G)

end Rank.Face
