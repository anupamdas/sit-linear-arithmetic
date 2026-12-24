import Blocks.Pairing

/-!
# Growth and separation of finite keys

Comparisons are multiplicative. An early unequal digit suffices even
when all later digits of the competing key are chosen adversarially.
-/
namespace Blocks.Rank
open Blocks.Search

variable {p q a b : List Digit} {x y j k m n : Nat}

theorem powers (a n : Nat) :
    2 * 2^(1 + a*2^(n+1)) = (2^(1 + a*2^n))^2 := by
  rw [← Nat.pow_mul,← Nat.pow_succ',Nat.pow_succ 2 n,← Nat.mul_assoc]
  congr 1
  omega

theorem run_estimate (p : List Digit) :
    2^(1+3*2^p.length) ≤ run 0 p+16 ∧ run 0 p+33 ≤ 2^(1+5*2^p.length) := by
  induction p with
  | nil => decide
  | cons d p ih =>
    rw [List.length_cons,run]
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      rw [powers]
      exact Nat.le_trans (Nat.pow_le_pow_left ih.1 2) (pair_lower _ _)
    · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
      rw [powers]
      exact Nat.le_trans (pair_upper _ _) (Nat.pow_le_pow_left ih.2 2)

theorem key_estimate (p : List Digit) :
    2^(1+3*2^p.length) ≤ key p+16 ∧ key p+33 ≤ 2^(1+5*2^p.length) := by
  simpa only [key,List.length_reverse] using run_estimate p.reverse

theorem depth_gap (h : p.length < q.length) :
    2^(2^p.length)*(key p+33) ≤ key q+16 := by
  calc
    _ ≤ 2^(2^p.length)*2^(1+5*2^p.length) :=
      Nat.mul_le_mul_left _ (key_estimate p).2
    _ = 2^(1+3*2^(p.length+1)) := by
      rw [← Nat.pow_add,Nat.pow_succ 2 p.length]; congr 1; omega
    _ ≤ 2^(1+3*2^q.length) := Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) 1)
    _ ≤ _ := (key_estimate q).1

theorem scale_step {f g : Nat} (h : f*(x+33) ≤ g*(y+16)) (d e : Digit) :
    f^2*(pair x (16+d.val)+33) ≤ g^2*(pair y (16+e.val)+16) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [Nat.mul_left_comm 2 (f^2),Nat.mul_left_comm 2 (g^2)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (pair_upper x d))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (pair_lower y e))
  rw [← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left h _

theorem scale_run {f g : Nat} (h : f*(x+33) ≤ g*(y+16))
    (e : p.length = q.length) :
    f^(2^p.length)*(run x p+33) ≤ g^(2^p.length)*(run y q+16) := by
  induction p generalizing q with
  | nil => simpa [run] using
      (show f*(x+33) ≤ g*(run y q+16) from by
        rw [show q = [] from List.length_eq_zero_iff.mp e.symm]; exact h)
  | cons d p ih =>
    cases q with
    | nil => contradiction
    | cons c q =>
      rw [List.length_cons,Nat.pow_succ,Nat.pow_mul,Nat.pow_mul,run,run]
      exact scale_step (ih (Nat.succ.inj e)) d c

theorem scale_key {f g : Nat} (h : f*(key a+33) ≤ g*(key b+16))
    (e : p.length = q.length) :
    f^(2^p.length)*(key (a ++ p)+33) ≤ g^(2^p.length)*(key (b ++ q)+16) := by
  rw [key_append,key_append]
  simpa only [List.length_reverse] using scale_run h
    (p := p.reverse) (q := q.reverse) (by simpa)

theorem bernoulli (u n : Nat) :
    (u+n)*u^n ≤ (u+1)^n*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (u+(n+1))*u ≤ (u+n)*(u+1) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = ((u+(n+1))*u)*u^n := by ac_rfl
      _ ≤ (u+n)*(u+1)*u^n := Nat.mul_le_mul_right _ h
      _ = (u+n)*u^n*(u+1) := by ac_rfl
      _ ≤ (u+1)^n*u*(u+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem gain {u : Nat} (hu : 0 < u) (hj : u ≤ 2^j) (k : Nat) :
    2^(2^k) * u^(2^(j+k)) ≤ (u+1)^(2^(j+k)) := by
  have h : 2 * u^(2^j) ≤ (u+1)^(2^j) := by
    apply Nat.le_of_mul_le_mul_right _ hu
    calc
      _ = (2*u)*u^(2^j) := by ac_rfl
      _ ≤ (u+2^j)*u^(2^j) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := bernoulli _ _
  have a := Nat.pow_le_pow_left h (2^k)
  rwa [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at a

/-- j depends only on the two fixed, unequal prefixes. -/
theorem prefix_gap (h : key a+33 < key b+16) (hj : key a+33 ≤ 2^j)
    (he : p.length = q.length) (hl : p.length = j+k) :
    2^(2^k)*(key (a ++ p)+33) ≤ key (b ++ q)+16 := by
  let u := key a+33
  have hu : 0 < u := Nat.succ_pos _
  have hv : (u+1)*(key a+33) ≤ u*(key b+16) := by
    change (u+1)*u ≤ _
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ h
  have s := scale_key hv he
  rw [hl] at s
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hu (n := 2^(j+k)))
  rw [← Nat.mul_assoc,Nat.mul_comm (u^(2^(j+k)))]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (gain hu hj k)) s

theorem digit_gap {d e : Digit} (p : List Digit) (h : d < e) :
    key (p ++ [d])+33 < key (p ++ [e])+16 := by
  rw [key_snoc,key_snoc]
  have := pair_spread (key p) h
  omega

theorem digit_separation {d e : Digit} (h : d < e) (hj : key (a ++ [d])+33 ≤ 2^j)
    (he : p.length = q.length) (hl : p.length = j+k) :
    2^(2^k)*(key (a ++ d::p)+33) ≤ key (a ++ e::q)+16 := by
  rw [List.append_cons a d p,List.append_cons a e q]
  exact prefix_gap (digit_gap a h) hj he hl

end Blocks.Rank

