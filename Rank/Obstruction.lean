import Rank.Sparse

/-!
# The obstruction to covering the required threshold row

A finite number of choices of shifts is allowed. In each choice the dyadic
multipliers can vary freely in a fixed magnitude window. Every individual
representation may use its own finite set of large scales and an unbounded
integer times the grid spacing.
-/

namespace Rank.Spectrum

open Finset

variable {K I J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def bound (B : K) : ℕ → K
  | 0 => B
  | n+1 => 2 * bound B n * bound B n

variable {B H : K} {d : ℕ} (S : Spectrum K) (F : K → K)

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem bound_eq (B : K) (n : ℕ) :
    2*bound B n = (2*B)^(2^n) := by
  induction n with
  | zero => simp [bound]
  | succ n ih =>
    rw [pow_succ,pow_mul,←ih,bound]
    ring

private theorem fit (hB : 1 ≤ B) (hd : (2*B)^(2^d) < S.Q) {i : ℕ} (hi : i ≤ d) :
    2*bound B i < S.Q := by
  rw [bound_eq]
  have step : (2:ℕ)^i ≤ 2^d := Nat.pow_le_pow_right (by decide) hi
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by linarith : (1:K) ≤ 2*B) step) hd

private def estimates (hB : 1 ≤ B) (hd : (2*B)^(2^d) < S.Q) : Estimates K d where
  coeff n := S.Small (bound B n)
  row n := S.Row F (bound B n)
  coeff_step := by
    intro n _ a b c d ha hb hc h
    exact S.small_step ha hb hc h
  row_step := by
    intro n _ a b t u v w ha hb ht hu
    exact S.row_step ha hb ht hu
  final := by
    intro n hn t ht
    have h : 0 ≤ bound B n := by
      have p := bound_eq B n
      have nn : 0 ≤ (2*B)^(2^n) := pow_nonneg (by linarith) _
      linarith
    exact S.rigid h (S.fit hB hd hn) ht

/-- Within each class even the arbitrary sparse error terms disappear. -/
theorem reconstruct (s : Finset I) (θ : I → K)
    (hB : 1 ≤ B) (hd : (2*B)^(2^s.card) < S.Q) :
    ∃ α : I → K, ∀ (r : K) (u : I → K), (∀ i ∈ s, S.Small B (u i)) →
      S.Row F B r (∑ i ∈ s, u i * θ i) → (∑ i ∈ s, α i * u i) = r := by
  let X := {x : K × (I → K) // (∀ i ∈ s, S.Small B (x.2 i)) ∧
    S.Row F B x.1 (∑ i ∈ s, x.2 i * θ i)}
  obtain ⟨α,h⟩ := (S.estimates F hB hd).reconstruct s le_rfl θ
    (fun x : X => x.val.2) (fun x => x.val.1)
    (fun x => x.property.1) (fun x => x.property.2)
  refine ⟨α,fun r u hu hr => ?_⟩
  exact (sum_congr rfl (fun i _ => mul_comm (α i) (u i))).trans
    (h ⟨(r,u),hu,hr⟩)

/-- No cover of a grid meeting every wide subinterval, even with arbitrary
translations, a finite number of dyadic terms and varying sparse corrections. -/
theorem obstruction (D : Scale K) (hH : 0 < H) (s : Finset I) (classes : Finset J)
    (θ : J → I → K) (grid : K → Prop) (hB : 1 ≤ B) (hd : (2*B)^(2^s.card) < S.Q)
    (hits : ∀ a b, 0 ≤ a → b ≤ H → Wide H a b →
      ∃ z, a ≤ z ∧ z ≤ b ∧ grid z) :
    ¬ ∀ r, grid r → ∃ j ∈ classes, ∃ u : I → K,
      (∀ i ∈ s, D.carrier (u i) ∧ S.Small B (u i)) ∧
      S.Row F B r (∑ i ∈ s, u i * θ j i) := by
  choose α h using fun j => S.reconstruct F s (θ j) hB hd
  intro cover
  apply D.grid_exclusion hH s classes α grid hits
  intro r hr
  obtain ⟨j,hj,u,hu,e⟩ := cover r hr
  exact ⟨j,hj,u,fun i hi => (hu i hi).1,h j r u (fun i hi => (hu i hi).2) e⟩

/-- A unit mesh suffices over a nonstandard interval. -/
theorem wide_hits (hH : ∀ n : ℕ, (n:K) < H) (grid : K → Prop)
    (roundUp : ∀ a, 0 ≤ a → a + 1 ≤ H → ∃ z, a ≤ z ∧ z ≤ a+1 ∧ grid z)
    (a b : K) (ha : 0 ≤ a) (hb : b ≤ H) (hw : Wide H a b) :
    ∃ z, a ≤ z ∧ z ≤ b ∧ grid z := by
  obtain ⟨n,h⟩ := hw
  have lt : 1 < b - a := lt_of_mul_lt_mul_left
    (by rw [mul_one]; exact (hH n).trans_le h) (Nat.cast_nonneg n)
  have ab : a+1 ≤ b := by linarith
  obtain ⟨z,hz,hz',g⟩ := roundUp a ha (ab.trans hb)
  exact ⟨z,hz,hz'.trans ab,g⟩

end Rank.Spectrum
