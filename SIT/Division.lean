import SIT.Semiring
import SIT.Order
import SIT.Induct

/-!
# Division with remainder in every model of bounded induction

The quotient, remainder and product are all bounded by the current
dividend. The induction formula needs only the divisor as a parameter.
The induction ranges over the structure itself.
-/

namespace SIT.Semantics.RingOps

open Form

variable {D : Type} {M : Str D}

private def someBelow (i : Nat) (body : Fm) : Fm := neg (bd i 0 (neg body))

/-- Variable 0 is the dividend, 2 the divisor, 3 the quotient, 4 the
remainder, and 5 the product. The auxiliary variable 1 never occurs. -/
def divisionFormula : Fm :=
  someBelow 3 (someBelow 4 (someBelow 5
    (conj (neg (atom (.le 2 4)))
      (conj (atom (.mul 3 2 5)) (atom (.add 5 4 0))))))

theorem divisionFormula_bounded : divisionFormula.bounded = true := by decide

theorem divisionFormula_fresh : 1 ∉ divisionFormula.vars := by decide

variable (R : RingOps M)

/-- All three witnesses are explicitly bounded. -/
def DivWitness (x y : D) : Prop :=
  ∃ q, M.le q x ∧ ∃ r, M.le r x ∧ ∃ m, M.le m x ∧
    ¬ M.le y r ∧ R.mulFn q y = m ∧ R.addFn m r = x

theorem divisionFormula_sat (σ : Val D) :
    M.sat σ divisionFormula ↔ R.DivWitness (σ 0) (σ 2) := by
  classical
  simp [divisionFormula, someBelow, Str.sat_conj, Str.sat, Str.atomic,
    Semantics.set, DivWitness, R.mul_iff, R.add_iff]

private theorem at_zero {y : D} (hy : ¬ M.le y (R.emb 0)) :
    R.DivWitness (R.emb 0) y :=
  ⟨_, R.refl _, _, R.refl _, _, R.refl _, hy,
    (R.mul_comm _ _).trans (R.mul_zero y), R.add_zero _⟩

private theorem at_succ {d e y : D} (hy : ¬ M.le y (R.emb 0)) (hs : M.succ d e)
    (h : R.DivWitness d y) : R.DivWitness e y := by
  obtain ⟨q, hq, r, hr, m, hm, hlt, hmul, hadd⟩ := h
  have he := (R.succ_iff d e).mp hs
  have hde : M.le d e := (R.le_iff d e).mpr ⟨_, he⟩
  have inc (z : D) (hz : M.le z d) : M.le (R.addFn z (R.emb 1)) e := by
    rw [← he]
    exact (R.add_le _ _ _).mpr hz
  have hsum : R.addFn m (R.addFn r (R.emb 1)) = e := by
    rw [← R.add_assoc, hadd, he]
  by_cases carry : M.le y (R.addFn r (R.emb 1))
  · have boundary : R.addFn r (R.emb 1) = y := R.antisymm (R.discrete hlt) carry
    refine ⟨_, inc q hq, _, R.least _, _, R.refl _, hy, ?_, R.add_zero e⟩
    rw [R.mul_comm, R.mul_add, R.mul_one, R.mul_comm y q, hmul, ← boundary, hsum]
  · exact ⟨_, R.toStandard.trans hq hde, _, inc r hr, _, R.toStandard.trans hm hde,
      carry, hmul, hsum⟩

theorem division_bounded (ind : M.Induction) (x y : D) (hy : y ≠ R.emb 0) :
    R.DivWitness x y := by
  let σ : Val D := fun _ => y
  have small : ¬ M.le y (R.emb 0) := fun h => hy (R.antisymm h (R.least y))
  have iff_at (d : D) : M.sat (set σ 0 d) divisionFormula ↔ R.DivWitness d y :=
    R.divisionFormula_sat (set σ 0 d)
  apply (iff_at x).mp
  refine Str.induct ind σ divisionFormula divisionFormula_bounded divisionFormula_fresh ?_ ?_ x
  · intro d hd
    rw [iff_at, (R.zero d).mp hd]
    exact R.at_zero small
  · intro d e hs h
    exact (iff_at e).mpr (R.at_succ small hs ((iff_at d).mp h))

theorem division (ind : M.Induction) (x y : D) (hy : y ≠ R.emb 0) :
    ∃ q r, R.addFn (R.mulFn q y) r = x ∧ ¬ M.le y r := by
  obtain ⟨q, _, r, _, m, _, hl, hm, ha⟩ := R.division_bounded ind x y hy
  exact ⟨q, r, by rw [hm, ha], hl⟩

theorem mod_two (ind : M.Induction) (x : D) :
    ∃ q r, R.addFn (R.mulFn q (R.emb 2)) r = x ∧ M.le r (R.emb 1) := by
  have h2 : R.emb 2 ≠ R.emb 0 := fun h => absurd (R.inj h) (by decide)
  obtain ⟨q, r, he, hr⟩ := R.division ind x _ h2
  refine ⟨q, r, he, (R.lt_succ_iff r _).mp ?_⟩
  rw [R.add_emb]
  exact hr

/-- Any quotient that fits below the dividend is at most the quotient
of an exact decomposition with a small remainder. -/
theorem quotient_le {q u y v : D}
    (h : M.le (R.mulFn q y) (R.addFn (R.mulFn u y) v))
    (hv : ¬ M.le y v) : M.le q u := by
  apply Classical.byContradiction
  intro hq
  have hb := R.mul_le_mul_right y (R.discrete hq)
  rw [R.add_mul, R.one_mul] at hb
  exact hv ((R.add_le_left _ _ _).mp (R.trans hb h))

/-- Uniqueness needs only the base laws. -/
theorem division_unique {q r u v y : D}
    (he : R.addFn (R.mulFn q y) r = R.addFn (R.mulFn u y) v)
    (hr : ¬ M.le y r) (hv : ¬ M.le y v) : q = u ∧ r = v := by
  have hq : M.le q u := R.quotient_le (by rw [← he]; exact R.le_add_right _ _) hv
  have hu : M.le u q := R.quotient_le (by rw [he]; exact R.le_add_right _ _) hr
  have heq := R.antisymm hq hu
  subst u
  exact ⟨rfl, R.add_left_cancel he⟩

end SIT.Semantics.RingOps
