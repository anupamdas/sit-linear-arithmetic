import SIT.PowerInd
import SIT.Powers
import SIT.StringArithmetic

/-!
# Powers and radix places in arbitrary arithmetic models

Divisibility by a smaller power and closure of powers under multiplication
use bounded induction over the model itself. The congruence calculations
and identification on the standard initial segment need no induction in
the model.
-/

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D} (R : RingOps M) {x y : D}

/-- A radix place is a power of two congruent to one modulo fifteen. -/
def Radix (x : D) : Prop :=
  R.Pow x ∧ ∃ u, x = R.addFn (R.emb 1) (R.mulFn (R.emb 15) u)

private theorem fifteen_ne : R.emb 15 ≠ R.emb 0 :=
  fun h => absurd (R.inj h) (by decide)

private theorem two_ne : R.emb 2 ≠ R.emb 0 :=
  fun h => absurd (R.inj h) (by decide)

/-- Divisors and the corresponding quotients of a positive standard
    element are both standard. -/
theorem pow_standard_iff (n : Nat) :
    R.Pow (R.emb n) ↔ StringArithmetic.Pow2 n := by
  constructor
  · intro hp
    have hn : n ≠ 0 := fun eq => hp.1 (congrArg R.emb eq)
    refine ⟨Nat.pos_of_ne_zero hn, ?_⟩
    rintro d hd ⟨q, _, he⟩
    have hdiv : R.Dvd (R.emb d) (R.emb n) := ⟨R.emb q, by rw [R.mul_emb, he]⟩
    rcases hp.2 _ hdiv with h | ⟨u, hu⟩
    · exact Or.inl (R.inj h)
    · have hud : M.le u (R.emb d) :=
        R.dvd_le ⟨R.emb 2, by rw [R.mul_comm, hu]⟩ (R.dvd_ne_zero hdiv hp.1)
      obtain ⟨k,hk,rfl⟩ := R.small _ _ hud
      rw [R.mul_emb] at hu
      exact Or.inr ⟨k,Nat.le_trans hk hd,(R.inj hu).symm⟩
  · intro hp
    have hn : R.emb n ≠ R.emb 0 := fun eq => Nat.ne_of_gt hp.1 (R.inj eq)
    refine ⟨hn,?_⟩
    rintro d ⟨q,he⟩
    have hd : M.le d (R.emb n) := R.dvd_le ⟨q,he⟩ hn
    have hq : M.le q (R.emb n) := R.dvd_le ⟨d,by rw [R.mul_comm,he]⟩ hn
    obtain ⟨i,hi,rfl⟩ := R.small _ _ hd
    obtain ⟨j,hj,rfl⟩ := R.small _ _ hq
    rw [R.mul_emb] at he
    rcases hp.2 i hi ⟨j,hj,(R.inj he).symm⟩ with h | ⟨k,_,hk⟩
    · exact Or.inl (congrArg R.emb h)
    · exact Or.inr ⟨R.emb k, by rw [R.mul_emb,hk]⟩

theorem radix_standard (n : Nat) :
    R.Radix (R.emb n) ↔ StringArithmetic.Pow16 n := by
  rw [Radix, R.pow_standard_iff, StringArithmetic.Pow16]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u,hu⟩
    have hle : M.le u (R.mulFn (R.emb 15) u) := by
      by_cases hz : u = R.emb 0
      · rw [hz, R.mul_zero]
        exact R.refl _
      · have h := (R.mul_le _ _ u hz).mpr ((R.le 1 15).mpr (by decide))
        rwa [R.one_mul] at h
    have hun : M.le u (R.emb n) := by
      rw [hu]
      exact R.trans hle (R.le_add_left _ _)
    obtain ⟨k,hk,rfl⟩ := R.small _ _ hun
    rw [R.mul_emb,R.add_emb] at hu
    exact ⟨k,hk,R.inj hu⟩
  · rintro ⟨k,_,hk⟩
    exact ⟨R.emb k,by rw [R.mul_emb,R.add_emb,hk]⟩

theorem radix_one : R.Radix (R.emb 1) :=
  (R.radix_standard 1).mpr ((StringArithmetic.pow16_iff _).mpr ⟨0,rfl⟩)

theorem radix_least (hx : R.Radix x) (hne : x ≠ R.emb 1) : M.le (R.emb 16) x := by
  obtain ⟨u,hu⟩ := hx.2
  have hn : u ≠ R.emb 0 := by
    intro he
    apply hne
    rw [hu,he,R.mul_zero,R.add_zero]
  have h := (R.mul_le _ _ _ R.fifteen_ne).mpr ((R.one_le_iff u).mpr hn)
  rw [R.one_mul,R.mul_comm u] at h
  rw [hu, ← show R.addFn (R.emb 1) (R.emb 15) = R.emb 16 from R.add_emb 1 15,
    R.add_le_left]
  exact h

/-- Doubling a nonzero value strictly increases it. -/
private theorem smaller_half (hn : x ≠ R.emb 0) : R.LT x (R.mulFn (R.emb 2) x) := by
  have h := (R.add_lt_left _ _ x).mpr ((R.pos_iff x).mpr hn)
  rwa [R.add_zero, ← R.two_mul] at h

private theorem residue_product
    (hx : R.Radix x) (hy : R.Radix y) :
    ∃ w, R.mulFn x y = R.addFn (R.emb 1) (R.mulFn (R.emb 15) w) := by
  obtain ⟨u, hu⟩ := hx.2
  obtain ⟨v, hv⟩ := hy.2
  refine ⟨R.addFn v (R.mulFn u y), ?_⟩
  rw [hu, R.add_mul, R.one_mul, R.mul_assoc, R.mul_add, ← R.add_assoc, ← hv]

/-- If x and x*q have residue one, so does the positive quotient q.
    The order comparison supplies the missing subtraction witness. -/
private theorem residue_quotient {q : D} (hx : R.Radix x) (hy : R.Radix y)
    (hq : R.Pow q) (eq : R.mulFn x q = y) :
    ∃ w, q = R.addFn (R.emb 1) (R.mulFn (R.emb 15) w) := by
  obtain ⟨u, hu⟩ := hx.2
  obtain ⟨v, hv⟩ := hy.2
  rw [hu, R.add_mul, R.one_mul, R.mul_assoc, hv] at eq
  have hle : M.le (R.mulFn u q) v := by
    apply (R.mul_le _ _ _ R.fifteen_ne).mp
    rw [R.mul_comm _ (R.emb 15), R.mul_comm v (R.emb 15)]
    apply (R.add_le_left _ _ (R.emb 1)).mp
    rw [← eq]
    exact (R.add_le _ _ _).mpr ((R.one_le_iff q).mpr hq.1)
  obtain ⟨w, hw⟩ := (R.le_iff _ _).mp hle
  refine ⟨w, R.add_cancel (z := R.mulFn (R.emb 15) (R.mulFn u q)) ?_⟩
  rw [eq, R.add_assoc, ← R.mul_add, R.add_comm w, hw]

/-- Keep the original product as a bound while halving the first factor. -/
theorem pow_mul (ind : M.Induction) (hx : R.Pow x) (hy : R.Pow y) :
    R.Pow (R.mulFn x y) := by
  refine R.pow_mul_induct ind y (R.mulFn x y) ?_ x hx (R.refl _)
  intro z ih hz hle
  by_cases he : z = R.emb 1
  · rw [he, R.one_mul]
    exact hy
  obtain ⟨u, hu, hp⟩ := R.pow_decomp hz he
  have hlt : R.LT u z := by rw [hu]; exact R.smaller_half hp.1
  have bound := R.trans ((R.mul_le _ _ y hy.1).mpr (R.le_of_lt hlt)) hle
  have recu := ih u hlt hp bound
  rw [hu, R.mul_assoc]
  exact R.pow_double ind recu

/-- Cancel the common factor of two, descending on the larger power. -/
theorem pow_dvd (ind : M.Induction) (hx : R.Pow x) (hy : R.Pow y)
    (hle : M.le x y) : R.Dvd x y := by
  refine R.pow_dvd_induct ind ?_ y x hle hy hx
  intro v ih u huv hv hu
  by_cases he : u = R.emb 1
  · rw [he]
    exact R.dvd_one_left _
  have hv1 : v ≠ R.emb 1 := by
    intro eq
    apply he
    apply R.antisymm
    · rwa [eq] at huv
    · exact (R.one_le_iff u).mpr hu.1
  obtain ⟨u', hu', pu⟩ := R.pow_decomp hu he
  obtain ⟨v', hv', pv⟩ := R.pow_decomp hv hv1
  have hlt : R.LT v' v := by rw [hv']; exact R.smaller_half pv.1
  rw [hu', hv', R.mul_comm _ u', R.mul_comm _ v'] at huv
  have small := (R.mul_le _ _ _ R.two_ne).mp huv
  obtain ⟨q, hq⟩ := ih v' hlt u' small pv pu
  exact ⟨q, by rw [hu', hv', R.mul_assoc, hq]⟩

theorem pow_compare (ind : M.Induction) (hx : R.Pow x) (hy : R.Pow y)
    (hle : M.le x y) : ∃ q, R.Pow q ∧ R.mulFn x q = y := by
  obtain ⟨q, hq⟩ := R.pow_dvd ind hx hy hle
  exact ⟨q, R.pow_factor hy ⟨x, (R.mul_comm q x).trans hq⟩, hq⟩

theorem radix_mul (ind : M.Induction) (hx : R.Radix x) (hy : R.Radix y) :
    R.Radix (R.mulFn x y) :=
  ⟨R.pow_mul ind hx.1 hy.1, R.residue_product hx hy⟩

theorem radix_split (ind : M.Induction) (hx : R.Radix x) (hy : R.Radix y)
    (hle : M.le x y) : ∃ q, R.Radix q ∧ R.mulFn x q = y := by
  obtain ⟨q, hq, eq⟩ := R.pow_compare ind hx.1 hy.1 hle
  exact ⟨q, ⟨hq, R.residue_quotient hx hy hq eq⟩, eq⟩

end SIT.Semantics.RingOps
