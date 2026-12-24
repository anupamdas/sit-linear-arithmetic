import Rank.Scales
import Blocks.Seed

/-!
# The local Cantor recurrence at a nonstandard depth

Only standard initial segments are ever turned into Lean lists. All
remaining positions are in the ambient arithmetic and comparison
induction is applied to the given field reader.
-/

namespace Rank
open Blocks.Rank
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def cantor (x y : K) := (x+y)*(x+y+1)/2+y

theorem pair_cast (x y : ℕ) : ((pair x y:ℕ):K) = cantor (x:K) (y:K) := by
  have h := congrArg (Nat.cast : ℕ → K) (two_tri (x+y))
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
  rw [pair,Nat.cast_add,cantor]
  linarith

variable {A : Binary K}

namespace Binary
variable (A)

theorem standard (n : ℕ) : A.P (n:K) = ((2^n:ℕ):K) := by
  induction n with
  | zero => simp [A.pzero]
  | succ n ih =>
    rw [Nat.cast_succ,A.psucc (A.cast _),ih,pow_succ',Nat.cast_mul,Nat.cast_ofNat]

def field (t i w : K) := A.part t i - A.P w * A.part t (i+w)
def digitKey (t j : K) := A.field t (6*(A.P j-1)) (6*A.P j)

theorem readable {f g : K → K} (t : K) (a : Expression A.fl A.P f)
    (b : Expression A.fl A.P g) :
    Expression A.fl A.P (fun j => A.field t (f j) (g j)) :=
  ((Expression.val t).div a.exp).round.sub
    (b.exp.mul (((Expression.val t).div (a.add b).exp).round))

theorem record (t : K) : Expression A.fl A.P (A.digitKey t) :=
  A.readable t ((Expression.val 6).mul (Expression.var.exp.sub (.val 1)))
    ((Expression.val 6).mul Expression.var.exp)

end Binary

structure Trail (A : Binary K) where
  h : K
  hz : A.Z h
  deep : Unlimited h
  d : K → Digit
  t : K
  initial : A.digitKey t 0 = 0
  step : ∀ j, A.Z j → 0 ≤ j → j < h →
    A.digitKey t (j+1) = cantor (A.digitKey t j) (16 + ((d j).val:K))
  nn : ∀ j, A.Z j → 0 ≤ j → j ≤ h → 0 ≤ A.digitKey t j

namespace Trail
variable (T : Trail A) {j : K}

def val (i : K) := A.digitKey T.t i
def final := T.val T.h
def seed (n : ℕ) := (List.range n).map (fun i : ℕ => T.d (i:K))

theorem v0 : T.val 0 = 0 := T.initial

theorem nonneg (z : A.Z j) (p : 0 ≤ j) (e : j ≤ T.h) :
    0 ≤ T.val j := T.nn _ z p e

theorem next (z : A.Z j) (p : 0 ≤ j) (e : j < T.h) :
    T.val (j+1) = cantor (T.val j) (16+((T.d j).val:K)) := T.step _ z p e

theorem seed_length (n : ℕ) : (T.seed n).length = n := by simp [seed]

theorem seed_take {m n : ℕ} (h : m ≤ n) : (T.seed n).take m = T.seed m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact List.take_of_length_le (T.seed_length m).le
  | succ k ih =>
    have e : T.seed (m+k+1) = T.seed (m+k) ++ [T.d ((m+k:ℕ):K)] := by
      simp [seed,List.range_succ]
    rw [←Nat.add_assoc,e,List.take_append_of_le_length (by rw [seed_length]; omega),ih]

theorem at_cast (n : ℕ) : T.val n = ((key (T.seed n):ℕ):K) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,T.v0]
    change (0:K) = ((0:ℕ):K)
    rw [Nat.cast_zero]
  | succ n ih =>
    have e : T.seed (n+1) = T.seed n ++ [T.d (n:K)] := by
      simp [seed,List.range_succ]
    rw [Nat.cast_succ,T.next (A.cast _) (Nat.cast_nonneg _) (T.deep n),ih,e,key_snoc,
      pair_cast,Nat.cast_add,Nat.cast_ofNat]

theorem lower (z : A.Z j) (p : 0 ≤ j) (e : j < T.h) :
    (T.val j+16)^2 ≤ 2*(T.val (j+1)+16) := by
  rw [T.next z p e,cantor]
  have d := Nat.cast_nonneg (α := K) (T.d j).val
  have v := T.nonneg z p e.le
  linarith [mul_nonneg d v,mul_nonneg d d]

theorem upper (z : A.Z j) (p : 0 ≤ j) (e : j < T.h) :
    2*(T.val (j+1)+33) ≤ (T.val j+33)^2 := by
  rw [T.next z p e,cantor]
  have d := Nat.cast_nonneg (α := K) (T.d j).val
  have q : ((T.d j).val:K) ≤ 14 := by
    have f : (T.d j).val ≤ 14 := Nat.le_of_lt_succ (T.d j).isLt
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := K)).mpr f
  have v := T.nonneg z p e.le
  linarith [mul_le_mul_of_nonneg_right q v,mul_le_mul_of_nonneg_right q d]

end Trail
end Rank
