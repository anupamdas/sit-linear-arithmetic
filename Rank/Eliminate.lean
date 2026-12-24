import Rank.Dyadic

/-!
# Elimination with bounded coefficients

The rows may be indexed by an arbitrary external type. There are only
finitely many columns. The targets and the scalar products need not be equal.
We propagate a relation between them, recording how the coefficient bounds
change with each pivot. The conclusion is an exact simultaneous solution.
-/

namespace Rank
open Finset
variable {K I X : Type*} [Field K]

/-- Stage 0 is the original system. At a pivot, clear the new column
without dividing. The last axiom is applied only after elimination. -/
structure Estimates (K : Type*) [Field K] (dim : ℕ) where
  coeff : ℕ → K → Prop
  row : ℕ → K → K → Prop
  coeff_step : ∀ {n}, n < dim → ∀ {a b c d},
    coeff n a → coeff n b → coeff n c → coeff n d → coeff (n+1) (a*c-b*d)
  row_step : ∀ {n}, n < dim → ∀ {a b t u v w},
    coeff n a → coeff n b → row n t v → row n u w →
      row (n+1) (a*t-b*u) (a*v-b*w)
  final : ∀ {n}, n ≤ dim → ∀ {t}, row n t 0 → t = 0

private def dot (s : Finset I) (f z : I → K) := ∑ i ∈ s, f i * z i

private theorem expand (s : Finset I) (f g z : I → K) (a b : K) :
    dot s (fun j => a*f j - b*g j) z = a * dot s f z - b * dot s g z := by
  simp only [dot,mul_sum,← sum_sub_distrib,sub_mul,mul_assoc]

private theorem pivot [DecidableEq I] {i : I} {s : Finset I} (hi : i ∈ s)
    (f g z : I → K) :
    dot (s.erase i) (fun j => g i * f j - f i * g j) z =
      g i * dot s f z - f i * dot s g z := by
  rw [← expand]
  unfold dot
  conv_rhs => rw [← add_sum_erase _ _ hi]
  simp [mul_comm (g i) (f i)]

private theorem update [DecidableEq I] {i : I} {s : Finset I} (hi : i ∈ s)
    (f z : I → K) (a : K) :
    dot s f (Function.update z i a) = dot s f z + f i * (a-z i) := by
  have e : dot (s.erase i) f (Function.update z i a) = dot (s.erase i) f z := by
    apply sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h (w : I → K) : dot s f w = f i * w i + dot (s.erase i) f w :=
    (add_sum_erase _ _ hi).symm
  rw [h,h z,e,Function.update_self]
  ring

namespace Estimates

variable {d n : ℕ} (E : Estimates K d)

private theorem solve (s : Finset I) (hd : n + s.card ≤ d)
    (θ : I → K) (f : X → I → K) (t : X → K)
    (cf : ∀ x, ∀ i ∈ s, E.coeff n (f x i))
    (rows : ∀ x, E.row n (t x) (dot s (f x) θ)) :
    ∃ α : I → K, ∀ x, dot s (f x) α = t x := by
  classical
  induction s using Finset.strongInductionOn generalizing n f t with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, ∃ p, f p i ≠ 0
    · obtain ⟨i,hi,p,hp⟩ := h
      have hn : n < d := by have := card_pos.mpr ⟨i,hi⟩; omega
      let g := fun x j => f p i * f x j - f x i * f p j
      let u := fun x => f p i * t x - f x i * t p
      have cg : ∀ x, ∀ j ∈ s.erase i, E.coeff (n+1) (g x j) :=
        fun x j hj => E.coeff_step hn (cf p i hi) (cf x i hi)
          (cf x j (mem_of_mem_erase hj)) (cf p j (mem_of_mem_erase hj))
      have next : ∀ x, E.row (n+1) (u x) (dot (s.erase i) (g x) θ) := by
        intro x
        unfold g
        rw [pivot hi]
        exact E.row_step hn (cf p i hi) (cf x i hi) (rows x) (rows p)
      have hd' : n + 1 + (s.erase i).card ≤ d := by
        rw [card_erase_of_mem hi]; omega
      obtain ⟨z,hz⟩ := ih _ (erase_ssubset hi) hd' g u cg next
      refine ⟨Function.update z i (z i + (t p - dot s (f p) z) / f p i),?_⟩
      intro x
      have e := hz x
      unfold g u at e
      rw [pivot hi] at e
      rw [update hi,add_sub_cancel_left]
      apply mul_left_cancel₀ hp
      rw [mul_add, mul_left_comm (f p i) (f x i), mul_div_cancel₀ _ hp]
      calc
        _ = (f p i * dot s (f x) z - f x i * dot s (f p) z) + f x i * t p := by ring
        _ = _ := by rw [e]; ring
    · have h0 : ∀ x, dot s (f x) θ = 0 := by
        intro x
        apply sum_eq_zero
        intro i hi
        rw [show f x i = 0 from by_contra fun bad => h ⟨i,hi,x,bad⟩, zero_mul]
      refine ⟨θ,fun x => ?_⟩
      have e := rows x
      rw [h0] at e ⊢
      exact (E.final (by omega) e).symm

/-- Exact reconstruction from approximate rows. -/
theorem reconstruct (s : Finset I) (hd : s.card ≤ d)
    (θ : I → K) (f : X → I → K) (t : X → K)
    (cf : ∀ x, ∀ i ∈ s, E.coeff 0 (f x i))
    (rows : ∀ x, E.row 0 (t x) (∑ i ∈ s, f x i * θ i)) :
    ∃ α : I → K, ∀ x, ∑ i ∈ s, f x i * α i = t x :=
  E.solve s (by simpa) θ f t cf rows

end Estimates
end Rank
