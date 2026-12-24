import Rank.Heights

/-!
# Amplification past the standard initial piece

The short comparison at reserve d uses the ordinary list theorem.
The square iterations after that point use an open comparison induction
on the ambient fields. In particular the depth is not a Lean natural.
-/

namespace Rank.Trail
open Blocks.Rank
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {T U : Trail A}

theorem amplify {m t : K} (hm : A.Z m) (lm : 0 ≤ m) (ht : A.Z t) (mt : m ≤ t)
    (le : t ≤ T.h) (eq : T.h = U.h)
    (f : 2*(T.val m+33) ≤ U.val m+16) :
    A.P (A.P (t-m)) * (T.val t+33) ≤ U.val t+16 := by
  have a : Expression A.fl A.P (fun j => A.P (A.P (j-m)) * (T.val j+33)) :=
    (Expression.var.sub (.val m)).exp.exp.mul ((A.record T.t).add (.val 33))
  have b : Expression A.fl A.P (fun j => U.val j+16) :=
    (A.record U.t).add (.val 16)
  apply A.induction a b hm ht lm mt
  · rw [sub_self,A.pzero,A.pone]
    exact f
  intro j hj lj jt ih
  have q : j < T.h := jt.trans_le le
  have r : j < U.h := eq ▸ q
  have nn := lm.trans lj
  have z := A.sub hj hm
  have p := A.pint z (by linarith)
  have jump : A.P (A.P (j+1-m)) = (A.P (A.P (j-m)))^2 := by
    rw [show j+1-m=j-m+1 by ring,A.psucc z,two_mul,A.padd p p,pow_two]
  rw [jump]
  have bv := T.nonneg hj nn q.le
  have nnv : 0 ≤ A.P (A.P (j-m)) * (T.val j+33) :=
    mul_nonneg (A.ppos _).le (by linarith)
  have e := pow_le_pow_left₀ nnv ih 2
  rw [mul_pow] at e
  have u := mul_le_mul_of_nonneg_left (T.upper hj nn q) (sq_nonneg (A.P (A.P (j-m))))
  linarith [U.lower hj nn r]

theorem ratio {m : ℕ} (s : T.h = U.h)
    (u : 2*(key (T.seed m)+33) ≤ key (U.seed m)+16) :
    A.P (A.P (T.h-m))*T.final ≤ U.final := by
  have a : 2*(T.val m+33) ≤ U.val m+16 := by
    rw [T.at_cast,U.at_cast]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α := K)).mpr u
  have e := amplify (A.cast m) (Nat.cast_nonneg _) T.hz (T.deep m).le le_rfl s a
  have v := A.pint (A.sub T.hz (A.cast m)) (sub_nonneg.mpr (T.deep m).le)
  have q := A.pge v (A.ppos _).le
  unfold final
  rw [← s]
  linarith

def Sized (G : Grid A) (T : Trail A) := Modest (A.P T.h) G.L

theorem trim_size (h : Sized G T) (m : ℕ) : Modest (A.P (T.h-m)) G.L := by
  apply Modest.trans h
  refine ⟨2^m,?_⟩
  rw [← A.standard m,← A.padd (A.cast _) (A.sub T.hz (A.cast m)),add_sub_cancel]

theorem seed_force (hx : Sized G T) (hy : Sized G U) (a : ¬G.Beyond T.final U.final)
    (b : ¬G.Beyond U.final T.final) (d : ℕ) :
    T.h = U.h ∧ T.seed d = U.seed d := by
  have s : T.h = U.h := by
    rcases lt_trichotomy T.h U.h with e|e|e
    · exact (a ⟨_,T.zp,hx,T.depth_gap U e⟩).elim
    · exact e
    exact (b ⟨_,U.zp,hy,U.depth_gap T e⟩).elim
  refine ⟨s,?_⟩
  let m := reserve d
  have u : Near 0 (key (T.seed m)) (key (U.seed m)) := by
    constructor
    · apply lt_of_not_ge
      intro v
      have e := A.pint (A.sub U.hz (A.cast m)) (sub_nonneg.mpr (U.deep m).le)
      exact b ⟨_,e,trim_size hy m,ratio s.symm v⟩
    apply lt_of_not_ge
    intro v
    have e := A.pint (A.sub T.hz (A.cast m)) (sub_nonneg.mpr (T.deep m).le)
    exact a ⟨_,e,trim_size hx m,ratio s v⟩
  have e : reserve d + 0 ≤ m := Nat.le_refl _
  have r := (u.prefix (d := d) (by rw [seed_length]; exact e)
      (by rw [seed_length]; exact e)).2
  have ld : d ≤ m := Nat.le_add_right .. 
  rwa [T.seed_take ld,U.seed_take ld] at r

end Rank.Trail
