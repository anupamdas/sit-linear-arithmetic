import Blocks.Halving

/-!
# Length estimates from polynomial induction alone

No successor-induction hypothesis occurs in the product estimates. The
upper estimate is proved first for x*(y+1), with the length of y on
the right. This handles the extra digit in an odd input.
-/
namespace Blocks.Weak
open SIT SIT.FragBuss SIT.Semantics SIT.FragDef SIT.Sharp

variable {D : Type} {R : Ops D} {Γ : Ctx D} {x y z : D}

theorem pinduct (h : PInduction R) {P : D → Prop}
    {σ : Val D} {e : Γ.X} (he : Γ.sat σ e)
    (defP : Pred R Γ.push (fun w => P w.2)) (zero : P R.zero)
    (step : ∀ y, P (R.half y) → P y) : ∀ y, P y := by
  obtain ⟨a,ha,v⟩ := defP.test
  have g (y) := v _ _ (Ctx.assign he y)
  exact fun y => (g y).mp (h _ ha _ _ ((g _).mpr zero)
    (fun d hd => (g _).mpr (step d ((g _).mp hd))) y)

theorem pinduct₀ (h : PInduction R) {P : D → Prop} (defP : Def1 R P)
    (zero : P R.zero) (step : ∀ y, P (R.half y) → P y) : ∀ y, P y :=
  pinduct h (Ctx.start R) (defP (Num.last R _)) zero step

theorem pinduct₁ (h : PInduction R) {P : D → D → Prop} (defP : Def2 R P)
    (x : D) (zero : P x R.zero) (step : ∀ y, P x (R.half y) → P x y) : ∀ y, P x y :=
  pinduct h (Ctx.addSat (Ctx.start R) x)
    (defP ((Num.param _ R x).lift (Ctx.ext _)) (Num.last R _)) zero step

variable (b : R.Basic)
include b

theorem half_le (x : D) : R.le (R.add (R.half x) (R.half x)) x := by
  rcases (b.half_iff _ x).mp rfl with e|e
  · rw [e]; exact b.discrete.refl _
  · exact (b.discrete.le_iff ..).mpr ⟨_,e⟩

theorem half_lt (ne : x ≠ R.zero) : ¬ R.le x (R.half x) := by
  intro he
  have f : R.half x = R.zero := by
    apply b.discrete.antisymm _ (b.discrete.least _)
    apply (b.discrete.add_le _ _ (R.half x)).mpr
    rw [b.discrete.zero_add]
    exact b.discrete.trans (half_le b x) he
  rw [f] at he
  exact ne (b.discrete.antisymm he (b.discrete.least _))

theorem half_len (e : x ≠ R.zero) : R.len x = R.succ (R.len (R.half x)) := by
  rcases (b.half_iff _ x).mp rfl with g|g
  · have nz : R.half x ≠ R.zero := by
      intro z
      rw [z,b.discrete.add_zero] at g
      exact e g.symm
    exact (congrArg R.len g.symm).trans (b.len_even _ nz)
  · exact (congrArg R.len g.symm).trans (b.len_odd _)

theorem len_le (h : PInduction R) : ∀ x, R.le (R.len x) x := by
  refine pinduct₀ h (P := fun x => R.le (R.len x) x) (fun hx => hx.len.leS hx) ?_ ?_
  · dsimp only
    rw [b.len_zero]; exact b.discrete.refl _
  intro a ih
  by_cases e : a = R.zero
  · rw [e,b.len_zero]; exact b.discrete.refl _
  rw [half_len b e]
  exact b.discrete.trans ((b.discrete.add_le _ _ _).mp ih) (b.discrete.discrete (half_lt b e))

theorem left_mono (x : D) (a : R.le y z) : R.le (R.mul x y) (R.mul x z) := by
  rw [b.discrete.mul_comm x y,b.discrete.mul_comm x z]
  exact b.discrete.mul_mono _ a

theorem product_ne (hx : x ≠ R.zero) (hy : y ≠ R.zero) : R.mul x y ≠ R.zero := by
  intro e
  have h := left_mono b x (b.discrete.one_le hy)
  rw [b.discrete.mul_one,e] at h
  exact hx (b.discrete.antisymm h (b.discrete.least _))

theorem add_step (x y : D) : R.add x (R.succ y) = R.succ (R.add x y) :=
  (b.discrete.add_assoc x y R.one).symm

theorem lower (h : PInduction R) (hx : x ≠ R.zero) (hy : y ≠ R.zero) :
    R.le (R.add (R.len x) (R.len y)) (R.succ (R.len (R.mul x y))) := by
  let P (x y : D) := y = R.zero ∨ R.le (R.add (R.len x) (R.len y)) (R.succ (R.len (R.mul x y)))
  have defP : Def2 R P := fun h1 h2 =>
    (h2.eqS (Num.zero ..)).or ((h1.len.add h2.len).leS (h1.mul h2).len.succ)
  have step : ∀ z, P x (R.half z) → P x z := by
    intro z ih
    by_cases e : z = R.zero
    · exact .inl e
    right
    by_cases zh : R.half z = R.zero
    · have g := (b.half_iff _ _).mp zh.symm
      rw [b.discrete.add_zero,b.discrete.succ_zero] at g
      rw [← g.resolve_left (Ne.symm e),b.discrete.mul_one,b.len_one]
      exact b.discrete.refl _
    have g := (show _ ∨ _ from ih).resolve_left zh
    have t := b.len_mono (left_mono b x (half_le b z))
    rw [b.discrete.mul_add,b.len_even _ (product_ne b hx zh)] at t
    rw [half_len b e,add_step b]
    exact (b.discrete.add_le _ _ _).mp (b.discrete.trans g t)
  exact (pinduct₁ h defP x (.inl rfl) step y).resolve_left hy

theorem half_succ_bound (y : D) :
    R.le (R.succ y) (R.add (R.succ (R.half y)) (R.succ (R.half y))) := by
  have f (x : D) : R.add (R.succ x) (R.succ x) = R.succ (R.succ (R.add x x)) := by
    unfold Functional.Ops.succ
    rw [← b.discrete.add_assoc (R.add x R.one),b.discrete.add_assoc x R.one x,
      b.discrete.add_comm R.one x,← b.discrete.add_assoc]
  rw [f]
  rcases (b.half_iff _ y).mp rfl with g|g
  · rw [g]; exact (b.discrete.le_iff ..).mpr ⟨_,rfl⟩
  · rw [g]; exact b.discrete.refl _

theorem upper_succ (h : PInduction R) (x y : D) :
    R.le (R.len (R.mul x (R.succ y))) (R.add (R.len x) (R.len y)) := by
  refine pinduct₁ h (P := fun x y =>
      R.le (R.len (R.mul x (R.succ y))) (R.add (R.len x) (R.len y)))
    (fun hx hy => (hx.mul hy.succ).len.leS (hx.len.add hy.len)) x ?_ ?_ y
  · dsimp only
    rw [b.discrete.succ_zero,b.discrete.mul_one,b.len_zero,b.discrete.add_zero]
    exact b.discrete.refl _
  intro z ih
  by_cases zx : x = R.zero
  · rw [zx,b.discrete.mul_comm,b.discrete.mul_zero,b.len_zero]
    exact b.discrete.least _
  by_cases e : z = R.zero
  · rw [e,b.discrete.succ_zero,b.discrete.mul_one,b.len_zero,b.discrete.add_zero]
    exact b.discrete.refl _
  have g := b.len_mono (left_mono b x (half_succ_bound b z))
  rw [b.discrete.mul_add,b.len_even _ (product_ne b zx (b.discrete.succ_ne_zero _))] at g
  rw [half_len b e,add_step b]
  exact b.discrete.trans g ((b.discrete.add_le _ _ _).mp ih)

theorem upper (h : PInduction R) (x y : D) :
    R.le (R.len (R.mul x y)) (R.add (R.len x) (R.len y)) :=
  b.discrete.trans (b.len_mono (left_mono b x ((b.discrete.le_iff ..).mpr
    ⟨R.one,rfl⟩))) (upper_succ b h x y)

end Blocks.Weak

