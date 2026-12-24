import Rank.Obstruction

/-!
# Perturbations and the local gap theorem

A small displacement is allowed separately at each point. The large terms
in a representation are not required to be the same across points. Only
the list of possible translations and dyadic coefficients is finite.
-/

namespace Rank
open Finset

variable {K I J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H a b x y e f : K}

def Tiny (H e : K) : Prop := ∀ n : ℕ, (n:K)*|e| < H

theorem Tiny.add (he : Tiny H e) (hf : Tiny H f) : Tiny H (e+f) := by
  intro n
  have u := he (2*n)
  have v := hf (2*n)
  rw [Nat.cast_mul, Nat.cast_ofNat] at u v
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg n))
  linarith

theorem Tiny.short (he : Tiny H e) (hw : Wide H a b) : |e| < b-a := by
  obtain ⟨n, hn⟩ := hw
  exact lt_of_mul_lt_mul_left ((he n).trans_le hn) (Nat.cast_nonneg n)

theorem Gaps.thick {P : K → Prop} (hH : 0 < H) (hp : Gaps H P) :
    Gaps H (fun z => ∃ w, P w ∧ Tiny H (z-w)) := by
  intro a b hab
  obtain ⟨u,v,hu,hv,hw,hg⟩ := hp a b hab
  have pos := hw.lt hH
  let t := (v-u)/4
  have h : Wide H 0 t := hw.quarter (by unfold t; linarith)
  refine ⟨u+t,v-t,?_,?_,hw.quarter (by unfold t; linarith),?_⟩
  · unfold t
    linarith
  · unfold t
    linarith
  rintro z hz hz' ⟨w,hw',ht⟩
  have f := ht.short h
  rw [abs_lt] at f
  exact hg w (by linarith) (by linarith) hw'

namespace Spectrum

variable (S : Spectrum K) {B : K}

/-- P consists of the integral terms at the separated large scales,
including an arbitrary multiple of R. The displacement e is negligible
at scale H. -/
def Near (D : Scale K) (B H : K) (s : Finset I) (classes : Finset J)
    (θ : J → I → K) (x : K) : Prop :=
  0 ≤ x ∧ x ≤ H ∧
  ∃ j ∈ classes, ∃ (u : I → K) (A : Finset K) (f : K → K) (e : K),
    (∀ i ∈ s, D.carrier (u i) ∧ S.Small B (u i)) ∧
    S.b ∈ A ∧ (∀ a ∈ A, S.scale a) ∧ (∀ a, S.integer (f a)) ∧
    (∀ a, a ∉ A → f a = 0) ∧ (∑ a ∈ A, S.cost a (f a)) ≤ B ∧
    Tiny H e ∧ x = (∑ a ∈ A, f a * a) + (∑ i ∈ s, u i * θ j i) + e

/-- Main local gap theorem. The separation budget is fully explicit. -/
theorem local_gaps (D : Scale K) (hH : 0 < H) (s : Finset I) (classes : Finset J)
    (θ : J → I → K) (hB : 1 ≤ B) (hd : (2*B)^(2^s.card) < S.Q)
    (fit : 2 * H * S.Q ≤ B * S.b) :
    Gaps H (S.Near D B H s classes θ) := by
  choose α ha using fun j => S.reconstruct id s (fun i => -θ j i) hB hd
  let c := fun j i => α j i + θ j i
  have g := Gaps.finite classes (fun j => D.Sums s (c j))
    (fun j _ => D.sums_gaps hH s (c j))
  apply (g.thick hH).mono
  rintro x ⟨xl,xh,j,hj,u,A,f,e,hu,hb,hs,hf,hz,hc,ht,hx⟩
  have row : S.Row id B (∑ a ∈ A, f a * a) (∑ i ∈ s, u i * -θ j i) := by
    refine ⟨A,f,e-x,hb,hs,hf,hz,hc,?_,rfl,?_⟩
    · have he := ht.short (show Wide H 0 H from ⟨1,by simp⟩)
      rw [sub_zero] at he
      refine le_trans (mul_le_mul_of_nonneg_right ?_ S.qp.le) fit
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg xl]
      linarith
    · simp only [mul_neg, sum_neg_distrib]
      rw [hx]
      ring
  have h := ha j _ u (fun i hi => (hu i hi).2) row
  refine ⟨∑ i ∈ s, c j i * u i,⟨j,hj,u,fun i hi => (hu i hi).1,rfl⟩,?_⟩
  have key : (∑ i ∈ s, θ j i * u i) = ∑ i ∈ s, u i * θ j i :=
    sum_congr rfl (fun _ _ => mul_comm _ _)
  simp only [c,add_mul,sum_add_distrib,key,h]
  rwa [hx,add_sub_cancel_left]

/-- Adding pointwise identification errors, such as the distance from a
threshold bit to a transition, also preserves a wide missing interval. -/
theorem missing (D : Scale K) (hH : 0 < H) (s : Finset I) (classes : Finset J)
    (θ : J → I → K) (hB : 1 ≤ B) (hd : (2*B)^(2^s.card) < S.Q)
    (fit : 2 * H * S.Q ≤ B * S.b) :
    ∃ x y, 0 ≤ x ∧ y ≤ H ∧ Wide H x y ∧
      ∀ z, x ≤ z → z ≤ y → ∀ w, S.Near D B H s classes θ w → ¬ Tiny H (z-w) := by
  obtain ⟨x,y,hx,hy,hw,hg⟩ := ((S.local_gaps D hH s classes θ hB hd fit).thick hH)
    0 H ⟨1,by simp⟩
  exact ⟨x,y,hx,hy,hw,fun z hl hr w hw' ht => hg z hl hr ⟨w,hw',ht⟩⟩

end Spectrum
end Rank
