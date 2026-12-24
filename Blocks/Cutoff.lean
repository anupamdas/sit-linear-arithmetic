import Blocks.Board

/-!
# Dyadic cutoff

For m printed tokens and l its binary length we find a cutoff t
between 2^(l/3) and 2^(2l/3) with l*t*r ≤ 10*m for the count r
of long lines. The same cutoff satisfies l*t ≤ m and l ≤ t.
No counting over sets or infinite cardinal arithmetic is needed.
-/
namespace Blocks.Search
open SIT SIT.Form SIT.Replay

def bits (n : Nat) := n.log2 + 1

theorem bits_pos (n : Nat) : 0 < bits n := Nat.succ_pos _
theorem bits_up (n : Nat) : n < 2 ^ bits n := by
  by_cases e : n = 0
  · subst n; exact Nat.two_pow_pos _
  · exact (Nat.log2_lt e).mp (Nat.lt_succ_self _)

theorem bits_lo {n : Nat} (h : n ≠ 0) :
    2 ^ (bits n - 1) ≤ n := Nat.log2_self_le h

def total (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f a n + f (a+n)

def one (v j : Nat) := if 2^j < v then 2^j else 0

def fee (p : List Fm) (j : Nat) := 2^j * (long (2^j) p).length

theorem fee_cons (a : Fm) (p : List Fm) (j : Nat) :
    fee (a::p) j = one a.len j + fee p j := by
  by_cases h : 2^j < a.len
  · simp [fee,long,one,h,Nat.mul_add,Nat.add_comm]
  · simp [fee,long,one,h]

theorem one_total (v a n : Nat) :
    total (one v) a n < 2^(a+n) ∧ total (one v) a n ≤ 2*v := by
  induction n with
  | zero => exact ⟨Nat.two_pow_pos _,Nat.zero_le _⟩
  | succ n ih =>
    rw [total,← Nat.add_assoc a n 1,Nat.pow_succ']
    unfold one at *
    split <;> omega

theorem fee_total (p : List Fm) (a n : Nat) :
    total (fee p) a n ≤ 2 * cost weight p := by
  induction p with
  | nil =>
    suffices total (fee []) a n = 0 by omega
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih]; simp [fee,long]
  | cons f p ih =>
    have e : total (fee (f::p)) a n =
        total (one f.len) a n + total (fee p) a n := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ih => rw [total,total,total,ih,fee_cons]; omega
    have h := (one_total f.len a n).2
    rw [e,cost,weight]
    omega

theorem averaging (f : Nat → Nat) (a n : Nat) (h : 0 < n) :
    ∃ j, a ≤ j ∧ j < a+n ∧ n * f j ≤ total f a n := by
  suffices ∃ j, a ≤ j ∧ j < a+n ∧ ∀ i, a ≤ i → i < a+n → f j ≤ f i by
    obtain ⟨j,hj,hj',lo⟩ := this
    refine ⟨j,hj,hj',?_⟩
    suffices ∀ k, k ≤ n → k * f j ≤ total f a k from this n (Nat.le_refl _)
    intro k
    induction k with
    | zero => simp [total]
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul,total]
      exact Nat.add_le_add (ih (by omega)) (lo _ (by omega) (by omega))
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      exact ⟨a,by omega,by omega,fun i hi hl => by rw [show i = a by omega]; exact Nat.le_refl _⟩
    obtain ⟨j,hj,hj',lo⟩ := ih (by omega)
    by_cases e : f j ≤ f (a+n)
    · refine ⟨j,hj,by omega,fun i hi hl => ?_⟩
      by_cases ht : i = a+n
      · exact ht.symm ▸ e
      · exact lo _ hi (by omega)
    · refine ⟨a+n,by omega,by omega,fun i hi hl => ?_⟩
      by_cases ht : i = a+n
      · rw [ht]; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge e)) (lo _ hi (by omega))

theorem geometric (q : Nat) (hq : 5 ≤ q) : 3*q+3 ≤ 2^q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases e : q = 4
    · subst q; decide
    have := ih (by omega)
    rw [Nat.pow_succ']
    omega

theorem internal_power {l j : Nat} (hl : 24 ≤ l) (lo : l ≤ 3*j)
    (hi : 3*j ≤ 2*l) : l ≤ 2^j ∧ l*2^j ≤ 2^(l-1) := by
  constructor
  · exact Nat.le_trans (by omega) (geometric j (by omega))
  · have u := geometric (l-1-j) (by omega)
    have v : l ≤ 2^(l-1-j) := by omega
    have e : (l-1-j)+j = l-1 := by omega
    have eq := Nat.pow_add 2 (l-1-j) j
    rw [e] at eq
    rw [eq]
    exact Nat.mul_le_mul_right _ v

structure Saving (p : List Fm) (l t : Nat) : Prop where
  lo : l ≤ t
  hi : l*t ≤ cost weight p
  total : l*(t*(long t p).length) ≤ 10 * cost weight p

theorem cutoff_at (p : List Fm) (l : Nat) (hl : 24 ≤ l)
    (hcost : 2^(l-1) ≤ cost weight p) :
    ∃ j, l ≤ 3*j ∧ 3*j ≤ 2*l ∧ Saving p l (2^j) := by
  obtain ⟨j,hj,hj',hjf⟩ := averaging (fee p) ((l+2)/3) (l/4) (by omega)
  have h1 : l ≤ 3*j := by omega
  have h2 : 3*j ≤ 2*l := by omega
  have g := internal_power hl h1 h2
  refine ⟨j,h1,h2,g.1,Nat.le_trans g.2 hcost,?_⟩
  have hc := Nat.le_trans hjf (fee_total p _ _)
  have v := Nat.mul_le_mul_right (fee p j) (show l ≤ 5*(l/4) by omega)
  rw [Nat.mul_assoc] at v
  change l * fee p j ≤ _
  omega

theorem cutoff (p : List Fm) (hl : 24 ≤ bits (cost weight p)) :
    ∃ t, Saving p (bits (cost weight p)) t := by
  have h : cost weight p ≠ 0 := by
    intro h
    rw [h] at hl
    simp [bits] at hl
  obtain ⟨j,_,_,s⟩ := cutoff_at p _ hl (bits_lo h)
  exact ⟨_,s⟩

end Blocks.Search

