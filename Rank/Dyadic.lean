import Rank.Gaps
import Mathlib.Data.Finset.Max

/-!
# A finite union of sums of dyadic progressions has a gap

All shifts, coefficients and interval centres are field elements. The proof
applies to non-Archimedean ordered fields. The set of powers can have
nonstandard exponents. Only the number of summands is standard.
-/

namespace Rank.Scale
open Finset

variable {K I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (D : Scale K) {H u : K}

theorem band (c t : K) (n : ℕ) :
    ∃ s : Finset K, ∀ d, D.carrier d → 0 < t → t ≤ |c| * d →
      |c| * d ≤ (n : K) * t → d ∈ s := by
  by_cases ht : 0 < t
  · by_cases hc : c = 0
    · exact ⟨∅,fun _ _ _ h _ => (not_le.mpr ht (by simpa [hc] using h)).elim⟩
    have hc' := abs_pos.mpr hc
    obtain ⟨s,hs⟩ := D.cover _ (div_pos ht hc') n
    refine ⟨s,fun d hd _ hl hr => hs d hd ?_ ?_⟩
    · exact (div_le_iff₀ hc').mpr (by rwa [mul_comm])
    · rw [← mul_div_assoc]
      exact (le_div_iff₀ hc').mpr (by rwa [mul_comm])
  · exact ⟨∅,fun _ _ h => (ht h).elim⟩

/-- Fix a term whose size is within a standard factor of the interval. -/
theorem singles (c : K) (hu : 0 < u) (n : ℕ) (hn : 0 < n) :
    ∃ s : Finset K, ∀ d, D.carrier d → u ≤ (n : K) * |c*d| →
      |c*d| ≤ 4*u → d ∈ s := by
  have hp : 0 < (n:K) := Nat.cast_pos.mpr hn
  obtain ⟨s,hs⟩ := D.band c (u / n) (4*n)
  refine ⟨s,?_⟩
  intro d hd hl hr
  rw [abs_mul, abs_of_pos (D.pos hd)] at hl hr
  apply hs d hd (div_pos hu hp)
  · exact (div_le_iff₀ hp).mpr (by rwa [mul_comm])
  · rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_cancel₀ u hp.ne']
    exact hr

/-- If two nonzero terms have comparable size, their scale ratio has
only finitely many options. -/
theorem ratios (a b : K) (n : ℕ) :
    ∃ s : Finset K, ∀ d e, D.carrier d → D.carrier e →
      0 < |b*e| → |b*e| ≤ |a*d| → |a*d| ≤ (n:K)*|b*e| → d/e ∈ s := by
  obtain ⟨s,hs⟩ := D.band a |b| n
  refine ⟨s,?_⟩
  intro d e hd he hb hl hr
  have ep := D.pos he
  simp only [abs_mul, abs_of_pos ep, abs_of_pos (D.pos hd)] at hb hl hr
  apply hs _ (D.quot hd he)
  · exact pos_of_mul_pos_left hb ep.le
  · rw [← mul_div_assoc, le_div_iff₀ ep]
    exact hl
  · rw [← mul_div_assoc, div_le_iff₀ ep, mul_assoc]
    exact hr

def Sums (s : Finset I) (c : I → K) (z : K) : Prop :=
  ∃ d : I → K, (∀ i ∈ s, D.carrier (d i)) ∧ (∑ i ∈ s, c i * d i) = z

private theorem bound_by_peak (s : Finset I) (f : I → K) (M : K)
    (hm : ∀ i ∈ s, |f i| ≤ M) :
    |∑ i ∈ s, f i| ≤ (s.card : K) * M := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum hm

private theorem second_peak [DecidableEq I] {s : Finset I} {f : I → K} {i : I}
    (hi : i ∈ s) (h : 2*|∑ j ∈ s, f j| < |f i|) :
    ∃ j ∈ s.erase i, 0 < |f j| ∧ |f i| ≤ ((2*s.card : ℕ):K)*|f j| := by
  have e := add_sum_erase s f hi
  have hh := abs_sub (∑ j ∈ s, f j) (∑ j ∈ s.erase i, f j)
  rw [show (∑ j ∈ s, f j) - (∑ j ∈ s.erase i, f j) = f i by linarith] at hh
  have hp : 0 < |∑ j ∈ s.erase i, f j| := by
    linarith [abs_nonneg (∑ j ∈ s, f j)]
  have ne : (s.erase i).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hp
    simp at hp
  obtain ⟨j,hj,hm⟩ := (s.erase i).exists_max_image (fun j => |f j|) ne
  have h1 := bound_by_peak _ f _ hm
  have h2 : ((s.erase i).card:K) ≤ s.card := Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  refine ⟨j,hj,?_,?_⟩
  · exact pos_of_mul_pos_right (hp.trans_le h3) (Nat.cast_nonneg _)
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith

private def merged [DecidableEq I] (c : I → K) (i j : I) (r : K) (k : I) :=
  c k + if k = j then c i * r else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem merge [DecidableEq I] {s : Finset I} {i j : I}
    {c d : I → K} (hi : i ∈ s) (hj : j ∈ s.erase i) (hp : d j ≠ 0) :
    ∑ k ∈ s.erase i, merged c i j (d i / d j) k * d k = ∑ k ∈ s, c k * d k := by
  simp only [merged, add_mul, ite_mul, zero_mul, sum_add_distrib]
  rw [sum_ite_eq' _ j, if_pos hj]
  conv_rhs => rw [← sum_erase_add _ _ hi]
  rw [mul_assoc, div_mul_cancel₀ _ hp]

/-- The elimination step. A largest term is bounded on the annulus,
or it has to cancel another large term. -/
private theorem on_annulus [DecidableEq I] {s : Finset I} (hne : s.Nonempty)
    (c : I → K) (hu : 0 < u)
    (ih : ∀ i ∈ s, ∀ c, Gaps H (D.Sums (s.erase i) c)) :
    Gaps H (fun z => (u ≤ |z| ∧ |z| ≤ 2*u) ∧ D.Sums s c z) := by
  choose A ha using fun i => D.singles (c i) hu s.card (card_pos.mpr hne)
  choose B hb using fun i j => D.ratios (c i) (c j) (2*s.card)
  have good : Gaps H (fun z => ∃ i ∈ s,
      (∃ a ∈ A i, D.Sums (s.erase i) c (z - c i * a)) ∨
      (∃ j ∈ s.erase i, ∃ b ∈ B i j, D.Sums (s.erase i) (merged c i j b) z)) := by
    apply Gaps.finite
    intro i hi
    apply Gaps.union
    · exact Gaps.finite _ _ fun _ _ => (ih i hi c).translate _
    · exact Gaps.finite _ _ fun _ _ => Gaps.finite _ _ fun _ _ => ih i hi _
  apply good.mono
  rintro z ⟨⟨h1,h2⟩,d,hd,rfl⟩
  obtain ⟨i,hi,hm⟩ := s.exists_max_image (fun i => |c i * d i|) hne
  refine ⟨i,hi,?_⟩
  by_cases small : |c i * d i| ≤ 4*u
  · left
    refine ⟨d i,ha i _ (hd i hi) (h1.trans (bound_by_peak s _ _ hm)) small,d,?_,?_⟩
    · exact fun j hj => hd j (mem_of_mem_erase hj)
    · exact eq_sub_of_add_eq (sum_erase_add _ _ hi)
  · right
    obtain ⟨j,hj,hp,hj'⟩ := second_peak (f := fun j => c j * d j) hi (by linarith)
    have dj := hd j (mem_of_mem_erase hj)
    refine ⟨j,hj,d i / d j,hb i j _ _ (hd i hi) dj hp (hm j (mem_of_mem_erase hj)) hj',
      d,fun k hk => hd k (mem_of_mem_erase hk),merge hi hj (D.pos dj).ne'⟩

theorem sums_gaps (hH : 0 < H) (s : Finset I) (c : I → K) :
    Gaps H (D.Sums s c) := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · intro a b hab
      obtain ⟨x,y,u,hx,hy,hw,hu,hz⟩ := hab.annulus hH
      have g := D.on_annulus hne c hu (fun i hi => ih _ (erase_ssubset hi))
      obtain ⟨v,w,hv,hw',hvw,hg⟩ := g x y hw
      exact ⟨v,w,hx.trans hv,hw'.trans hy,hvw,
        fun z hl hr h => hg z hl hr ⟨hz z (hv.trans hl) (hr.trans hw'),h⟩⟩
    · apply (gaps_zero hH).mono
      rintro z ⟨d,_,hs⟩
      simpa [not_nonempty_iff_eq_empty.mp hne] using hs

/-- Finite sets of shift choices and arbitrary finite coefficient lists
cannot cover a grid meeting every wide subinterval of [0,H]. -/
theorem grid_exclusion {J : Type*} (hH : 0 < H) (s : Finset I)
    (choices : Finset J) (c : J → I → K) (grid : K → Prop)
    (hits : ∀ a b, 0 ≤ a → b ≤ H → Wide H a b →
      ∃ z, a ≤ z ∧ z ≤ b ∧ grid z) :
    ¬ ∀ z, grid z → ∃ j ∈ choices, D.Sums s (c j) z := by
  have g := Gaps.finite choices (fun j => D.Sums s (c j)) (fun j _ => D.sums_gaps hH s _)
  have hw : Wide H 0 H := ⟨1,by simp⟩
  obtain ⟨a,b,ha,hb,hw',hg⟩ := g 0 H hw
  obtain ⟨z,hz,hz',hzg⟩ := hits a b ha hb hw'
  exact fun coverAll => hg z hz hz' (coverAll z hzg)

end Rank.Scale
