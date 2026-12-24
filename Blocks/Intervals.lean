import Blocks.Majorants

/-!
# Successor induction through a length in a PIND model

Apply polynomial induction to the clipped evaluation at the length of
the argument. The formula has a fixed guard restricting it to the
intended interval. Parameters can be arbitrary elements of the model.
-/
namespace Blocks.Weak
open SIT SIT.Semantics SIT.FragBuss SIT.FragDef SIT.Sharp Blocks.Local

variable {D : Type} {R : Ops D} {σ : Val D} {a : Formula} {i : Nat}
  {x w d : D} (b : R.Basic)

include b

theorem realizes (e : R.le d (R.len x)) : ∃ z, R.len z = d := by
  rcases (b.msp_iff x d _).mpr rfl with ⟨⟨_,rfl,le⟩,_⟩|⟨z,_,sz,_⟩
  · exact ⟨x,b.discrete.antisymm le e⟩
  · exact ⟨z,sz⟩

theorem length_induction (h : PInduction R) {Γ : Ctx D}
    {ρ : Val D} {u : Γ.X} {F : D → Prop} (hu : Γ.sat ρ u)
    (defF : Pred R Γ.push (fun y => F (R.len y.2)))
    (zero : F R.zero) (step : ∀ y, F y → F (R.succ y))
    (len : R.le d (R.len x)) : F d := by
  have init : F (R.len R.zero) := b.len_zero.symm ▸ zero
  have adv : ∀ z, F (R.len (R.half z)) → F (R.len z) := by
    intro z ih
    by_cases e : z = R.zero
    · exact e.symm ▸ init
    rw [half_len b e]
    exact step _ ih
  obtain ⟨v,rfl⟩ := realizes b len
  exact pinduct h (P := fun y => F (R.len y)) hu defF init adv v

theorem induction_below (h : PInduction R) (ha : a.bounded = true) (j : Nat)
    (σ : Val D) (len : R.le d (R.len x))
    (cap : ∀ z, R.le z d → covers R (R.len w) (set σ j z) a)
    (zero : R.sat (set σ j R.zero) a)
    (step : ∀ z, R.le (R.succ z) d → R.sat (set σ j z) a → R.sat (set σ j (R.succ z)) a) :
    R.sat (set σ j d) a := by
  let G (z : D) := clipped R w (set σ j z) a
  let F (z : D) := R.le z d → G z
  let Γ := frame (arity a) σ
  let Δ := Γ.addParam d
  let Θ := Δ.addParam w
  have ctx := Ctx.addSat (Ctx.addSat (in_frame (arity a) σ) d) w
  have defF : Pred R Θ.push (fun y => F (R.len y.2)) := by
    have env := (((frame_env R (arity a) σ).lift (Γ.addExt d)).lift (Δ.addExt w)).lift Θ.ext
    have hd := ((Num.param Γ R d).lift (Δ.addExt w)).lift Θ.ext
    have hw := (Num.param Δ R w).lift Θ.ext
    have hz := (Num.last R Θ).len
    exact (hz.leS hd).imp ((env.set j hz).rebound (Nat.le_refl _) ha hw)
  have init : F R.zero := fun le => (accurate b ha (cap _ le)).mpr zero
  have adv : ∀ y, F y → F (R.succ y) := by
    intro y e hy
    have l := b.discrete.trans (le_add b y R.one) hy
    exact (accurate b ha (cap _ hy)).mpr (step _ hy ((accurate b ha (cap _ l)).mp (e l)))
  exact (accurate b ha (cap d (b.discrete.refl _))).mp
    ((length_induction b h ctx defF init adv len) (b.discrete.refl _))

theorem sharp_below (h : PInduction R) (ha : a.test 0 = true) (j : Nat) (σ : Val D)
    (len : R.le d (R.len x))
    (zero : R.sat (set σ j R.zero) a)
    (step : ∀ z, R.le (R.succ z) d → R.sat (set σ j z) a → R.sat (set σ j (R.succ z)) a) :
    R.sat (set σ j d) a := by
  let F (z : D) := R.le z d → R.sat (set σ j z) a
  let Γ := frame (arity a) σ
  let Δ := Γ.addParam d
  have defF : Pred R Δ.push (fun y => F (R.len y.2)) := by
    have env := ((frame_env R (arity a) σ).lift (Γ.addExt d)).lift Δ.ext
    have hd := (Num.param Γ R d).lift Δ.ext
    have hz := (Num.last R Δ).len
    exact (hz.leS hd).imp ((env.set j hz).test (Nat.le_refl _) (test_length ha))
  have adv : ∀ y, F y → F (R.succ y) :=
    fun y e le => step y le (e (b.discrete.trans (le_add b y R.one) le))
  exact length_induction b h (Ctx.addSat (in_frame _ σ) d) defF (fun _ => zero) adv len
    (b.discrete.refl _)

end Blocks.Weak

