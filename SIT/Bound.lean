import SIT.Hilbert
import SIT.Words
import SIT.Coding

/-!
# Replay for numerical codes of ordinary Hilbert proofs

`Check` is an external relation on natural numbers. The proof below combines
the abstract replay theorem with the concrete four-bit alphabet. It assumes
the local proof blocks and the final conversion block. It does not assert
that this relation is represented by a particular arithmetic formula.
-/

namespace SIT.Bound

open Replay Words

/-- The number `n` encodes a nonempty derivation whose last line has code `a`. -/
def Check (b : List Fm) (n a : Nat) : Prop :=
  ∃ (p : List Fm) (A : Fm), proofCode (p ++ [A]) = n ∧ code A = a ∧
    Derivation (H b Empty) [] (p ++ [A])

variable {b : List Fm} {A B : Fm} {p : Nat}

theorem check_code_iff : Check b p (code A) ↔
    ∃ r, proofCode (r ++ [A]) = p ∧ Derivation (H b Empty) [] (r ++ [A]) := by
  constructor
  · rintro ⟨r, C, he, hc, hd⟩
    have h := code_inj hc
    subst C
    exact ⟨r, he, hd⟩
  · rintro ⟨r, he, hd⟩
    exact ⟨r, A, he, rfl, hd⟩

theorem provable_iff_check : Provable b A ↔ ∃ p, Check b p (code A) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨proofCode (r ++ [A]), r, A, rfl, rfl, hr⟩
  · rintro ⟨p, hp⟩
    obtain ⟨r, _, hr⟩ := check_code_iff.mp hp
    exact ⟨r, hr⟩

/-- The extra unit in `weight` is precisely the proof-line separator. -/
theorem cost_eq (r : List Fm) :
    cost weight r = (r.map Form.len).sum + r.length := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [cost, weight, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

theorem proofCode_cost (r : List Fm) :
    2 ^ (4 * cost weight r) ≤ proofCode r ∧
    proofCode r < 2 ^ (4 * cost weight r + 1) := by
  rw [cost_eq]
  exact proofCode_bounds r

/-- A nonempty input supplies at least one bit. Each fixed extra token
costs four bits, and the last bit is the packing sentinel. -/
theorem proofCode_affine {r t : List Fm} {c n : Nat}
    (hr : 0 < cost weight r) (ht : cost weight t ≤ c * cost weight r + n) :
    proofCode t < (proofCode r + 2) ^ (c + 4 * n + 1) := by
  have hlen : 4 * cost weight t + 1 ≤ (c + 4 * n + 1) * (4 * cost weight r) := by
    have h₁ := Nat.mul_le_mul_left 4 ht
    rw [Nat.mul_add, Nat.mul_left_comm 4 c] at h₁
    have h₂ := Nat.mul_le_mul_left (4 * n + 1) (by omega : 1 ≤ 4 * cost weight r)
    rw [Nat.mul_one] at h₂
    rw [Nat.add_assoc c, Nat.add_mul]
    omega
  have hq := Nat.lt_of_lt_of_le (proofCode_cost t).2
    (Nat.pow_le_pow_right (by decide) hlen)
  -- The even bound used by polynomial_of_linear_bits lies in [p, p+2].
  have hlow := (proofCode_cost r).1
  have hp : 2 ^ (4 * cost weight r) ≤ 2 * (proofCode r / 2 + 1) := by omega
  exact Nat.lt_of_lt_of_le (Coding.polynomial_of_linear_bits hp hq)
    (Nat.pow_le_pow_left (by omega) _)

variable {L : Fm → Fm} {K n : Nat}

/-- One explicit degree works for every proof of the chosen source formula.
The ending block can depend on that formula. -/
theorem replay_checked (h : Local (H b Empty) (H b Empty) weight weight L K)
    (tail : Block (H b Empty) weight [L A] B n) (p : Nat) (hp : Check b p (code A)) :
    ∃ q < (p + 2) ^ (2 * K + 4 * n + 1), Check b q (code B) := by
  obtain ⟨r, he, hr⟩ := check_code_iff.mp hp
  subst p
  obtain ⟨s, hs, hcost⟩ := replay_to h hr (by simp : A ∈ r ++ [A]) tail
  have hpos : 0 < cost weight (r ++ [A]) := by
    rw [cost_append, cost_single, weight]
    omega
  exact ⟨proofCode (s ++ [B]), proofCode_affine hpos hcost, s, B, rfl, rfl, hs⟩

theorem polynomial_replay (h : Local (H b Empty) (H b Empty) weight weight L K)
    (tail : Block (H b Empty) weight [L A] B n) :
    ∃ d : Nat, ∀ p, Check b p (code A) → ∃ q ≤ (p + 2) ^ d, Check b q (code B) := by
  refine ⟨2 * K + 4 * n + 1, ?_⟩
  intro p hp
  obtain ⟨q, hq, hcheck⟩ := replay_checked h tail p hp
  exact ⟨q, Nat.le_of_lt hq, hcheck⟩

end SIT.Bound
