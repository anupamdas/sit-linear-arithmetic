import Rank.Footprint

/-!
# Admission of the checking words of the aligned derivations

These are sufficient tests on set bit positions in the ambient word.
They are not part of the definition of provability.
-/

namespace Rank
open SIT SIT.FragBuss SIT.Sharp
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {R : Ops D}
  {x : D} {V : Face A R} {w s : K}

namespace Face

theorem lattice (len : V.small G (R.len x)) (l : Modest G.L s)
    (h : ∀ i, Bit R x i → ∃ k, A.Z k ∧ |V.val i-k*G.R| ≤ s) :
    V.present G x := by
  apply from_positions len Grid.Allowed.lattice l
  intro i b
  obtain ⟨k,e,q⟩ := h i b
  exact ⟨_,⟨k,e,rfl⟩,(abs_sub_comm ..).trans_le q⟩

theorem shifted_lattice (len : V.small G (R.len x)) (l : Modest G.L s) (a : K)
    (h : ∀ i, Bit R x i → ∃ k, A.Z k ∧ |V.val i-(a+k*G.R)| ≤ s) :
    V.present G x := by
  apply from_positions len ((Grid.Allowed.point a).sum Grid.Allowed.lattice) l
  intro i b
  obtain ⟨k,e,q⟩ := h i b
  exact ⟨_,⟨_,_,rfl,⟨k,e,rfl⟩,rfl⟩,(abs_sub_comm ..).trans_le q⟩

/-- The same bound covers the relative group suffixes whenever they
vanish at the groups other than the first on each page. -/
theorem directory (len : V.small G (R.len x))
    (h : ∀ i, Bit R x i → ∃ k, A.Z k ∧ 8*(k*G.R) ≤ V.val i ∧
      V.val i < 8*(k*G.R)+(G.L+3)) : V.present G x := by
  have h3 := Modest.num 3 G.nl
  rw [Nat.cast_ofNat] at h3
  apply lattice len ((Modest.base _).add h3)
  intro i b
  obtain ⟨k,z,l,u⟩ := h i b
  have p := A.zmul 8 z
  rw [Nat.cast_ofNat] at p
  exact ⟨_,p,abs_le.mpr ⟨by linarith [G.nl],by linarith⟩⟩

def AtSource (L : Atlas G P) (w i : K) :=
  ∃ T, L.sources T ∧ w ≤ 3*T.h+3 ∧
    ∃ j, A.Z j ∧ 0 ≤ j ∧ j ≤ T.h ∧ w*cantor T.final j ≤ i ∧ i < w*cantor T.final j+w

theorem table (L : Atlas G P) (z : A.Z w) (p : 0 ≤ w)
    (len : V.small G (R.len x))
    (fields : ∀ i, Bit R x i → AtSource L w (V.val i)) : V.present G x := by
  apply from_positions len (Grid.centers L w) (.base _)
  intro i b
  obtain ⟨T,s,y,j,u,f,r,a,d⟩ := fields i b
  have key : G.key T.final := (L.from_keys _).mpr ⟨_,s,rfl⟩
  have c := T.coeff p y f r
  rw [← L.exact_depth _ s] at c
  refine ⟨_,⟨_,key,_,A.mul z u,c,rfl⟩,?_⟩
  have e := T.offset p y f r
  rw [← L.exact_depth _ s] at e
  rw [cantor_sum T.final j] at a d
  have g := mul_nonneg p (T.residual f r).1
  exact abs_le.mpr ⟨by linarith,by linarith [G.nl]⟩

end Face
end Rank

