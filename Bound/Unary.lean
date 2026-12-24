import Bound.Queries
import Blocks.Presentation
import SIT.FragNat

/-! # The obstruction from the project's actual unary quotation convention -/
namespace SIT.Parikh
open Semantics FragBuss Words Form
noncomputable section

/-- Closed instances of the logical K axiom with an increasingly long variable. -/
def kLine (n : ℕ) : Fm := imp bot (imp (all n bot) bot)

theorem oneLine (A : Fm) : proofCode [A] < 32 * code A := by
  have p := (proofCode_bounds [A]).2
  have e : 4 * (([A].map Form.len).sum+[A].length) + 1 = 4*A.len + 5 := by
    simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
  rw [e,Nat.pow_add] at p
  have u := (code_bounds A).1
  rw [show 2^5=32 by decide] at p
  omega

theorem quote_length (a : ℕ) : (Numeral.num 2 a).len = 23*a+14 := by
  rw [Numeral.num_len,if_neg (by decide : 2 ≠ 0)]

theorem literal_lower (t : Graph.Test) (A : Fm) : 16^(23 * code A) ≤ code (Blocks.B t A) := by
  have e : 23 * code A ≤ (Blocks.B t A).len := by
    change 23 * code A ≤ (all 2 (imp (Numeral.num 2 (code A)) (ex 3 t.check))).len
    rw [len,len,quote_length]
    omega
  apply Nat.le_trans _ (code_bounds _).1
  change (2^4)^(23 * code A) ≤ _
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e)

theorem power_gap {a p n d : ℕ} (h : d ≤ n) (low : 2^(4*n) ≤ a)
    (high : a < 2^(4*n+1)) (m : p < 32*a) : (p+a+2)^d < 16^(23*a) := by
  have sq : (n+1)*(n+1) ≤ a := by
    have e : n+1 ≤ 2^n := Nat.lt_two_pow_self
    apply Nat.le_trans (Nat.mul_le_mul e e)
    rw [← Nat.pow_add]
    apply Nat.le_trans _ low
    change 2^(n+n) ≤ 2^(4*n)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have short : p + a + 2 ≤ 2^(4*n+7) := by
    rw [show 4*n+7 = (4*n+1)+6 by omega, Nat.pow_add]
    rw [show 2^6=64 by decide]
    change a < 2^(4*n+1) at high
    omega
  have e : (4*n+7)*d < 4*(23*a) := by
    have l := Nat.mul_le_mul_left (4*n+7) h
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at l sq ⊢
    omega
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left short d)
  change (2^(4*n+7))^d < (2^4)^(23 * a)
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_lt_pow_right (by decide) e

theorem unary_gap (d : ℕ) (t : Graph.Test) :
    (proofCode [kLine d] + code (kLine d) + 2)^d < code (Blocks.B t (kLine d)) := by
  have h : d ≤ (kLine d).len := by simp only [kLine,Form.len,varLen]; omega
  have q := code_bounds (kLine d)
  exact Nat.lt_of_lt_of_le (power_gap h q.1 q.2 (oneLine _)) (literal_lower t _)

theorem quota_nat (x d : ℕ) : quota standard.toOps x d = (x+2)^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ]
    change quota standard.toOps x d * (x+2) = _
    rw [ih]

theorem linear_bits {p q d : ℕ} (h : q ≤ (p+2)^d) :
    standard.len q ≤ (standard.len p + 2)*d + 1 := by
  rw [standard_length_cut,Nat.pow_succ,Nat.pow_mul]
  have e : p+2 ≤ 2^(standard.len p + 2) := by
    have l := (standard_length_cut p _).mp (Nat.le_refl _)
    rw [Nat.pow_add]
    rw [show 2^2=4 by decide]
    omega
  have g := Nat.le_trans h (Nat.pow_le_pow_left e d)
  have j := Nat.pow_pos (Nat.two_pow_pos (standard.len p + 2)) (n := d)
  omega

variable {C : Theory} {P G : Formula} {k j : ℕ}

/-- Only positive acceptance of the indicated one-line proofs and the
forward graph implication on their conclusion codes are used. -/
theorem unary_obstruction (t : Graph.Test) (c : Stable C) (m : C standard)
    (h : P.bounded = true) (g : Sigma G)
    (cert : ∀ n, reads standard P k (proofCode [kLine n]) (code (kLine n)))
    (sound : ∀ n b, reads standard G j (code (kLine n)) b →
        b = code (Blocks.B t (kLine n))) :
    ¬TotalReplay C P G k j := by
  intro valid
  obtain ⟨d,r⟩ := total_bounding k j c h g valid
  obtain ⟨b,q,le,_,u⟩ := r standard m (proofCode [kLine d]) (code (kLine d))
  rw [sound d b (u (cert d)).1,quota_nat] at le
  exact Nat.not_lt_of_le le (unary_gap d t)

end
end SIT.Parikh
