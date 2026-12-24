import Rank.Reading

/-!
# Address bounds for tables of the positive sources

At an unlimited depth h, a cubic cost in h fits within the band of
width |n|. The same band controls the coefficients multiplying each
source key.
-/

namespace Rank
open SIT
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {T : Trail A} {h w j : K}

theorem Binary.cube (A : Binary K) (z : A.Z h) (l : 10 ≤ h) :
    h*h*h ≤ A.P h := by
  have k : A.Z 10 := by simpa only [Nat.cast_ofNat] using A.cast 10
  apply A.induction (.mul (.mul .var .var) .var) (.exp .var) k z (by norm_num) l
  · have e := A.at_nat 10
    norm_num at e
    rw [e]
    norm_num
  intro i v a _ e
  rw [A.psucc v]
  have t := mul_nonneg (show 0 ≤ i-10 by linarith) (show 0 ≤ i by linarith)
  linarith [mul_nonneg (show 0 ≤ i-10 by linarith) (mul_self_nonneg i)]

theorem Trail.cubic (T : Trail A) : T.h*T.h*T.h ≤ A.P T.h := by
  have h := T.deep 10
  rw [Nat.cast_ofNat] at h
  exact A.cube T.hz h.le

theorem Trail.offset (T : Trail A) (pw : 0 ≤ w) (b : w ≤ 3*T.h+3)
    (p : 0 ≤ j) (e : j ≤ T.h) :
    w*(cantor 0 j+1) ≤ 16*A.P T.h := by
  have hh := T.deep 10
  rw [Nat.cast_ofNat] at hh
  have u : cantor 0 j+1 ≤ T.h*T.h := by
    unfold cantor
    have z := mul_nonneg (show 0 ≤ T.h-10 by linarith) T.deep.pos.le
    linarith [mul_self_le_mul_self p e]
  have f := mul_le_mul_of_nonneg_left u pw
  have g := mul_le_mul_of_nonneg_right (show w ≤ 4*T.h by linarith)
    (mul_self_nonneg T.h)
  linarith [T.cubic,A.ppos T.h]

theorem Trail.coeff (T : Trail A) (pw : 0 ≤ w) (b : w ≤ 3*T.h+3)
    (p : 0 ≤ j) (e : j ≤ T.h) :
    |w*j| ≤ 16*A.P T.h := by
  rw [abs_of_nonneg (mul_nonneg pw p)]
  exact (mul_le_mul_of_nonneg_left (show j ≤ cantor 0 j+1 by
    unfold cantor; linarith [mul_self_nonneg j]) pw).trans (T.offset pw b p e)

namespace Grid

variable {I : Type} {p : I → K → Prop}

theorem allowed_union (s : Finset I)
    (g : ∀ i ∈ s, G.Allowed (p i)) :
    G.Allowed (fun x => ∃ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Allowed.point (G := G) 0).smaller (by simp)
  | insert i s _ ih =>
    have z := ih (fun j h => g j (Finset.mem_insert_of_mem h))
    apply ((g i (Finset.mem_insert_self ..)).union z).smaller
    rintro x ⟨j,h,e⟩
    rcases Finset.mem_insert.mp h with rfl|h
    · exact .inl e
    exact .inr ⟨_,h,e⟩

def Centers (G : Grid A) (w x : K) :=
  ∃ c, G.key c ∧ ∃ z, A.Z z ∧ |z| ≤ G.L ∧ x = w*cantor c 0+z*c

theorem centers (L : Atlas G P) (w : K) : G.Allowed (G.Centers w) := by
  obtain ⟨s,h⟩ := L.finite
  unfold Centers
  simp only [← h]
  apply allowed_union
  intro i e
  have g := Allowed.lookup ((h _).mp e) 1
  rw [Nat.cast_one,one_mul] at g
  apply ((Allowed.point (G := G) (w*cantor i 0)).sum g).smaller
  rintro x ⟨z,a,b,rfl⟩
  exact ⟨_,_,rfl,⟨z,a,b,rfl⟩,rfl⟩

end Grid
end Rank

