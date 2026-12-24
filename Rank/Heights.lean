import Rank.Pieces

/-!
# Key bounds on nonstandard pieces
-/

namespace Rank
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {i j : K}

namespace Binary
variable (A)

theorem zi (n : ℕ) (h : A.Z i) (p : 0 ≤ i) :
    A.Z (1+(n:K)*A.P i) := A.add A.one (A.zmul n (A.pint h p))

theorem key_square (n : ℕ) (h : A.Z i) (p : 0 ≤ i) :
    2*A.P (1+(n:K)*A.P (i+1)) = (A.P (1+(n:K)*A.P i))^2 := by
  rw [pow_two,←A.padd (A.zi n h p) (A.zi n h p),← A.pone,
    ←A.padd A.one (A.zi n (A.add h A.one) (by linarith)),A.psucc h]
  congr 1
  ring

theorem at_nat (n : ℕ) : A.P (n:K) = (2:K)^n := by rw [A.standard,Nat.cast_pow,Nat.cast_ofNat]

end Binary

namespace Trail
variable (T : Trail A)

theorem low : A.P (1+3*A.P T.h) ≤ T.final + 16 := by
  have z : Expression A.fl A.P (fun i => A.P (1+3*A.P i)) :=
    ((Expression.val 1).add ((Expression.val 3).mul Expression.var.exp)).exp
  have u : Expression A.fl A.P (fun i => T.val i + 16) := (A.record T.t).add (.val 16)
  apply A.induction z u A.zero T.hz le_rfl T.deep.pos.le
  · rw [A.pzero,T.v0]
    have f := A.at_nat 4
    norm_num at f ⊢
    exact le_of_eq f
  intro i hi li ih le
  have q := A.key_square 3 hi li
  rw [Nat.cast_ofNat] at q
  have r := pow_le_pow_left₀ (A.ppos _).le le 2
  linarith [T.lower hi li ih]

theorem high : T.final + 33 ≤ A.P (1+5*A.P T.h) := by
  have z : Expression A.fl A.P (fun i => A.P (1+5*A.P i)) :=
    ((Expression.val 1).add ((Expression.val 5).mul Expression.var.exp)).exp
  have u : Expression A.fl A.P (fun i => T.val i + 33) := (A.record T.t).add (.val 33)
  apply A.induction u z A.zero T.hz le_rfl T.deep.pos.le
  · rw [A.pzero,T.v0]
    have f := A.at_nat 6
    norm_num at f ⊢
    linarith
  intro i hi li ih le
  have q := A.key_square 5 hi li
  rw [Nat.cast_ofNat] at q
  have r := pow_le_pow_left₀ (by linarith [T.nonneg hi li ih.le] : 0 ≤ T.val i+33) le 2
  linarith [T.upper hi li ih]

theorem zp : A.Z (A.P T.h) := A.pint T.hz T.deep.pos.le

theorem large : Unlimited (A.P T.h) := by
  have gt := A.dominates T.hz T.deep (Modest.base _) 1
  rw [Nat.cast_one,one_mul] at gt
  exact T.deep.mono gt.le

theorem bound : A.P (A.P T.h) ≤ T.final := by
  have lo := T.low
  have p := T.zp
  have u : A.P T.h + 1 ≤ 1+3*A.P T.h := by linarith [A.ppos T.h]
  have z : A.Z (1+3*A.P T.h) := by simpa only [Nat.cast_ofNat] using A.zi 3 T.hz T.deep.pos.le
  have f := A.pmono (A.add p A.one) z u
  rw [A.psucc p] at f
  have x := A.dominates p T.large (Modest.base _) 1
  rw [Nat.cast_one,one_mul] at x
  have e := T.large 16
  rw [Nat.cast_ofNat] at e
  linarith

theorem fp : 0 < T.final := (A.ppos _).trans_le T.bound

theorem depth_gap (U : Trail A) (e : T.h < U.h) :
    A.P (A.P T.h) * T.final ≤ U.final := by
  have a := A.double T.hz U.hz e
  have v : A.Z (1+5*A.P T.h) := by simpa only [Nat.cast_ofNat] using A.zi 5 T.hz T.deep.pos.le
  have w : A.Z (1+3*A.P U.h) := by simpa only [Nat.cast_ofNat] using A.zi 3 U.hz U.deep.pos.le
  have e' := A.pmono (A.add T.zp v) w (by linarith)
  rw [A.padd T.zp v] at e'
  have b := mul_le_mul_of_nonneg_left T.high (A.ppos (A.P T.h)).le
  have p := A.pge T.zp (A.ppos T.h).le
  linarith [U.low]

end Trail
end Rank
