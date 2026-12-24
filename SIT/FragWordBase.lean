import SIT.FragScale

/-!
# Bounded existential induction for ordinary word arithmetic

The original graph language embeds a small syntactic fragment with a single
bounded existential prefix. In particular, it needs neither sharp binders
nor any negations of subformulas with quantifiers after expansion to a
prefix of bounded existentials. The type `Weak` records just that scheme.
-/

namespace SIT.FragWord
open Semantics Form
variable {D : Type} {M : Str D}

def Weak (M : Str D) : Prop :=
  ∀ f : Fm, FragScale.existentialPrefix f = true → 1 ∉ f.vars → M.Valid f.inductionAx

private theorem open_bounded (a : Fm) (h : FragScale.openMatrix a = true) :
    a.bounded = true := by
  induction a with
  | atom => rfl
  | hole i _ => nomatch i
  | all | bd => contradiction
  | imp a b ia ib | iff a b ia ib =>
    have j := Bool.and_eq_true _ _ |>.mp h
    exact (Bool.and_eq_true _ _).mpr ⟨ia j.1,ib j.2⟩
  | neg a ia => exact ia h

theorem prefix_bounded (a : Fm) (h : FragScale.existentialPrefix a = true) :
    a.bounded = true := by
  cases a with
  | atom => rfl
  | hole i _ => nomatch i
  | neg b =>
    cases b with
    | bd i j x =>
      cases x with
      | neg c =>
        simp only [FragScale.existentialPrefix, Bool.and_eq_true] at h
        exact (Bool.and_eq_true _ _).mpr ⟨h.1,prefix_bounded c h.2⟩
      | _ => exact open_bounded _ h
    | _ => exact open_bounded _ h
  | _ => exact open_bounded _ h

theorem of_full (ind : M.Induction) : Weak M :=
  fun f hf => ind f (prefix_bounded f hf)

theorem induct (ind : Weak M) (σ : Val D) (a : Fm)
    (hb : FragScale.existentialPrefix a = true) (hf : 1 ∉ a.vars)
    (start : ∀ d, M.zero d → M.sat (set σ 0 d) a)
    (step : ∀ d e, M.succ d e → M.sat (set σ 0 d) a → M.sat (set σ 0 e) a)
    (d : D) : M.sat (set σ 0 d) a := by
  have erase (i j : D) :
      M.sat (set (set σ 1 i) 0 j) a ↔ M.sat (set σ 0 j) a := by
    apply M.sat_free
    intro k hk
    have h : k ≠ 1 := by
      intro he
      subst k
      exact hk (Form.fresh_of_not_mem_vars hf)
    simp [Semantics.set, h]
  have ax := ind a hb hf σ
  simp only [Form.inductionAx, Form.eq, Str.sat, Str.sat_conj, Str.atomic, set_self,
    set_other (by decide : 1 ≠ 0), erase] at ax
  exact ax ⟨start, fun i hi j hij => step i j hij (hi i rfl)⟩ d

/-- Transfer induction to a predicate using a single explicit prefix formula. -/
theorem induct_iff (ind : Weak M) (σ : Val D) (a : Fm)
    (hb : FragScale.existentialPrefix a = true) (hf : 1 ∉ a.vars)
    {P : D → Prop} (defP : ∀ d, M.sat (set σ 0 d) a ↔ P d)
    (start : ∀ d, M.zero d → P d)
    (step : ∀ d e, M.succ d e → P d → P e)
    (d : D) : P d := by
  apply (defP d).mp
  exact induct ind σ a hb hf (fun x h => (defP x).mpr (start x h))
    (fun x y s h => (defP y).mpr (step x y s ((defP x).mp h))) d

open RingOps
variable (R : RingOps M)

theorem division_shape : FragScale.existentialPrefix divisionFormula = true := by decide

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

theorem division_bounded (ind : Weak M) (x y : D) (hy : y ≠ R.emb 0) :
    R.DivWitness x y := by
  let σ : Val D := fun _ => y
  have small : ¬ M.le y (R.emb 0) := fun h => hy (R.antisymm h (R.least y))
  have iff_at (d : D) : M.sat (set σ 0 d) divisionFormula ↔ R.DivWitness d y :=
    R.divisionFormula_sat (set σ 0 d)
  apply (iff_at x).mp
  refine induct ind σ divisionFormula division_shape divisionFormula_fresh ?_ ?_ x
  · intro d hd
    rw [iff_at, (R.zero d).mp hd]
    exact at_zero R small
  · intro d e hs h
    exact (iff_at e).mpr (at_succ R small hs ((iff_at d).mp h))

theorem division (ind : Weak M) (x y : D) (hy : y ≠ R.emb 0) :
    ∃ q r, R.addFn (R.mulFn q y) r = x ∧ ¬ M.le y r := by
  obtain ⟨q, _, r, _, m, _, hl, hm, ha⟩ := division_bounded R ind x y hy
  exact ⟨q, r, by rw [hm, ha], hl⟩

theorem mod_two (ind : Weak M) (x : D) :
    ∃ q r, R.addFn (R.mulFn q (R.emb 2)) r = x ∧ M.le r (R.emb 1) := by
  have h2 : R.emb 2 ≠ R.emb 0 := fun h => absurd (R.inj h) (by decide)
  obtain ⟨q, r, he, hr⟩ := division R ind x _ h2
  refine ⟨q, r, he, (R.lt_succ_iff r _).mp ?_⟩
  rw [R.add_emb]
  exact hr

variable {a b : D}

/-- In the odd case division by two gives remainder one. -/
theorem odd_decomp (ind : Weak M) (ha : ¬ R.Even a) :
    ∃ q, R.addFn (R.mulFn (R.emb 2) q) (R.emb 1) = a := by
  obtain ⟨q, r, hq, hr⟩ := mod_two R ind a
  rw [R.mul_comm] at hq
  have hn : r ≠ R.emb 0 := by
    intro he
    rw [he, R.add_zero] at hq
    exact ha ⟨q, hq⟩
  have he := R.antisymm hr ((R.one_le_iff _).mpr hn)
  exact ⟨q, by rwa [← he]⟩

private theorem two_nz : R.emb 2 ≠ R.emb 0 := fun h => absurd (R.inj h) (by decide)

/-- If a product is even and its first factor is odd, the second factor
is even. In the equation 2(q b) + b = 2c, the order supplies the
difference between c and q b without introducing subtraction. -/
theorem even_of_even_mul (ind : Weak M) (ha : ¬ R.Even a)
    (h : R.Even (R.mulFn a b)) : R.Even b := by
  obtain ⟨q, rfl⟩ := odd_decomp R ind ha
  obtain ⟨c, hc⟩ := h
  rw [R.add_mul, R.one_mul, R.mul_assoc] at hc
  have hle : M.le (R.mulFn q b) c := by
    apply (R.mul_le_left _ _ _ (two_nz R)).mp
    rw [hc]
    exact R.le_add_right _ _
  obtain ⟨d, hd⟩ := (R.le_iff _ _).mp hle
  rw [← hd, R.mul_add] at hc
  exact ⟨d, R.add_left_cancel hc⟩

end SIT.FragWord
