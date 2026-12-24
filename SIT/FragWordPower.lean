import SIT.FragWordBase

/-!
# Products of scales under bounded existential induction

If an odd number d divides x*y and x is a power of two, simultaneously
halve the remaining factor u of x and the quotient (u*y)/d. The
remaining u stays a divisor of x. Each step decreases u until it is one.
All witnesses fit below x or x*y. The induction formula contains only
bounded existential quantifiers over an open matrix. In particular, the
predicate asserting that x is a power stays outside the induction.
-/
namespace SIT.FragWord
open Semantics Form
variable {D : Type} {M : Str D} (R : RingOps M)

private def exLe (i b : Nat) (a : Fm) : Fm := neg (bd i b (neg a))

/-- Variable 0 counts steps, 2,3 are x,y, 4 is d, 5 is the product bound,
    6 is one. The witnesses 7–11 are u,v,w,r,g with v*u=x, d*w=r=u*y
    and (if u≠1) g = stage+u. -/
def factorMatrix : Fm :=
  exLe 7 2 (exLe 8 2 (exLe 9 5 (exLe 10 5 (exLe 11 2
    (conj (atom (.mul 8 7 2))
      (conj (atom (.mul 7 3 10))
        (conj (atom (.mul 4 9 10))
          (imp (neg (Form.eq 7 6)) (atom (.add 0 7 11))))))))))

theorem factor_shape : FragScale.existentialPrefix factorMatrix = true := by decide
theorem factor_fresh : 1 ∉ factorMatrix.vars := by decide

def FactorStage (x y d h : D) : Prop :=
  ∃ u, R.Dvd u x ∧ R.Dvd d (R.mulFn u y) ∧ (u ≠ R.emb 1 → M.le (R.addFn h u) x)

theorem sat_factor (σ : Val D) (one : σ 6 = R.emb 1)
    (cap : σ 5 = R.mulFn (σ 2) (σ 3)) (hx : σ 2 ≠ R.emb 0) (hy : σ 3 ≠ R.emb 0) :
    M.sat σ factorMatrix ↔ FactorStage R (σ 2) (σ 3) (σ 4) (σ 0) := by
  classical
  simp only [factorMatrix, exLe, Str.sat_conj, Str.sat, Str.atomic, Form.eq,
    Semantics.set, R.mul_iff, R.add_iff]
  simp [one, cap, FactorStage]
  constructor
  · rintro ⟨u,_,v,_,w,_,r,_,g,hg,he,hf,hw,h⟩
    exact ⟨u, ⟨v,(R.mul_comm _ _).trans he⟩, ⟨w,hw.trans hf.symm⟩,fun ne => (h ne).symm ▸ hg⟩
  · rintro ⟨u, hv, ⟨w,hw⟩, h⟩
    have hu := R.dvd_le hv hx
    have nz := R.dvd_ne_zero hv hx
    obtain ⟨v,he⟩ := hv
    have ve := (R.mul_comm v u).trans he
    have vb := R.dvd_le ⟨u,ve⟩ hx
    have rb := R.mul_le_mul_right (σ 3) hu
    have wb := R.trans (R.dvd_le ⟨_,(R.mul_comm w _).trans hw⟩ (R.mul_ne_zero nz hy)) rb
    refine ⟨_,hu,_,vb,_,wb,_,rb,?_⟩
    by_cases e : u = R.emb 1
    · exact ⟨σ 2,R.refl _,ve,rfl,hw,fun ne => (ne e).elim⟩
    · exact ⟨_,h e,ve,rfl,hw,fun _ => rfl⟩

variable {x y d : D}

theorem factor_next (ind : Weak M) (hx : R.Pow x) (odd : ¬ R.Even d) (y h : D)
    (old : FactorStage R x y d h) : FactorStage R x y d (R.addFn h (R.emb 1)) := by
  obtain ⟨u,hu,⟨w,hw⟩,hb⟩ := old
  by_cases stop : u = R.emb 1
  · exact ⟨u,hu,⟨w,hw⟩,fun ne => (ne stop).elim⟩
  obtain ⟨a,ea,pa⟩ := R.pow_decomp (R.pow_factor hx hu) stop
  have da : R.Dvd a u := ⟨R.emb 2,(R.mul_comm _ _).trans ea.symm⟩
  rw [ea,R.mul_assoc] at hw
  obtain ⟨b,he⟩ := even_of_even_mul R ind odd (b := w) ⟨_,hw.symm⟩
  have n2 : R.emb 2 ≠ R.emb 0 := fun e => absurd (R.inj e) (by decide)
  rw [← he,← R.mul_assoc,R.mul_comm d (R.emb 2),R.mul_assoc] at hw
  refine ⟨a, R.dvd_trans da hu, ⟨b,R.mul_left_cancel n2 hw⟩,?_⟩
  intro _
  rw [R.add_assoc]
  apply R.trans _ (hb stop)
  apply (R.add_le_left _ _ _).mpr
  rw [ea, R.two_mul]
  exact (R.add_le _ _ _).mpr ((R.one_le_iff _).mpr pa.1)

/-- An odd divisor of x*y already divides y whenever x is a power of two. -/
theorem cancel_pow (ind : Weak M) (hx : R.Pow x) (hy : y ≠ R.emb 0)
    (odd : ¬ R.Even d) (dvd : R.Dvd d (R.mulFn x y)) : R.Dvd d y := by
  let σ : Val D
    | 2 => x
    | 3 => y
    | 4 => d
    | 5 => R.mulFn x y
    | _ => R.emb 1
  have iff_at (h : D) : M.sat (set σ 0 h) factorMatrix ↔ FactorStage R x y d h :=
    sat_factor R (set σ 0 h) rfl rfl hx.1 hy
  have run : FactorStage R x y d x := by
    apply induct_iff ind σ factorMatrix factor_shape factor_fresh iff_at
    · intro i hi
      rw [(R.zero _).mp hi]
      exact ⟨x,R.dvd_refl _,dvd,fun _ => by rw [R.zero_add]; exact R.refl _⟩
    · intro i j step ih
      rw [← (R.succ_iff _ _).mp step]
      exact factor_next R ind hx odd y i ih
  obtain ⟨u,hu,hd,h⟩ := run
  have done : u = R.emb 1 := by
    apply Classical.byContradiction
    intro ne
    exact R.lt_add_of_pos_right x ((R.pos_iff _).mpr (R.dvd_ne_zero hu hx.1)) (h ne)
  rwa [done, R.one_mul] at hd

theorem pow_double (ind : Weak M) (hx : R.Pow x) :
    R.Pow (R.mulFn (R.emb 2) x) := by
  have n2 : R.emb 2 ≠ R.emb 0 := fun e => absurd (R.inj e) (by decide)
  refine ⟨R.mul_ne_zero n2 hx.1, ?_⟩
  rintro a ⟨b, hb⟩
  by_cases ha : R.Even a
  · exact Or.inr ha
  obtain ⟨d, hd⟩ := even_of_even_mul R ind ha (b := b) ⟨x, hb.symm⟩
  rw [← hd, ← R.mul_assoc, R.mul_comm a (R.emb 2), R.mul_assoc] at hb
  exact hx.2 a ⟨d, R.mul_left_cancel n2 hb⟩

theorem pow_standard (ind : Weak M) (n : Nat) : R.Pow (R.emb (2 ^ n)) := by
  induction n with
  | zero => exact R.pow_one
  | succ n ih =>
    rw [Nat.pow_succ', ← R.mul_emb]
    exact pow_double R ind ih

theorem pow_mul (ind : Weak M) (hx : R.Pow x) (hy : R.Pow y) :
    R.Pow (R.mulFn x y) := by
  refine ⟨R.mul_ne_zero hx.1 hy.1, ?_⟩
  intro a ha
  by_cases ev : R.Even a
  · exact Or.inr ev
  exact hy.2 a (cancel_pow R ind hx hy.1 ev ha)

theorem radix_mul (ind : Weak M) (hx : R.Radix x) (hy : R.Radix y) :
    R.Radix (R.mulFn x y) := by
  refine ⟨pow_mul R ind hx.1 hy.1, ?_⟩
  obtain ⟨u, hu⟩ := hx.2
  obtain ⟨v, hv⟩ := hy.2
  refine ⟨R.addFn v (R.mulFn u y), ?_⟩
  rw [hu, R.add_mul, R.one_mul, R.mul_assoc, R.mul_add, ← R.add_assoc, ← hv]

theorem radix_split (ind : Weak M) (hx : R.Radix x) (hy : R.Radix y)
    (hle : M.le x y) : ∃ q, R.Radix q ∧ R.mulFn x q = y :=
  FragScale.radix_split R (ind _ FragScale.shape FragScale.fresh) hx hy hle

theorem block_split (ind : Weak M) {s t a : D} (hs : s ≠ R.emb 0)
    (ha : R.LT a (R.mulFn s t)) : ∃ b c, R.LT b s ∧ R.LT c t ∧ a = R.block s b c := by
  obtain ⟨c, b, he, hb⟩ := division R ind a s hs
  have eq : a = R.block s b c := by rw [R.block_division, he]
  exact ⟨b, c, hb, (R.block_lt_iff hb).mp (eq ▸ ha), eq⟩

end SIT.FragWord
