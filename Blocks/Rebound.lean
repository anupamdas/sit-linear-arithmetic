import Blocks.Cuts

/-!
# Replacing bounds by a single length

A sharp evaluation with an additional parameter w tests every original
bound as a guard inside the new range up to |w|. No coding of a vector
of witnesses is involved.
-/
namespace Blocks.Local
open SIT SIT.Semantics SIT.FragBuss SIT.FragDef SIT.Sharp

variable {D : Type} (R : Ops D) (w : D) (σ : Val D)

def clipped (σ : Val D) : Formula → Prop
  | .eq t s => R.eval σ t = R.eval σ s
  | .le t s => R.le (R.eval σ t) (R.eval σ s)
  | .imp a b => clipped σ a → clipped σ b
  | .iff a b => clipped σ a ↔ clipped σ b
  | .neg a => ¬ clipped σ a
  | .all .. | .ex .. => False
  | .ball i t a => ∀ v, R.le v (R.len w) → R.le v (R.eval σ t) →
      clipped (set σ i v) a
  | .bex i t a => ∃ v, R.le v (R.len w) ∧ R.le v (R.eval σ t) ∧
      clipped (set σ i v) a

def covers (σ : Val D) : Formula → Prop
  | .eq .. | .le .. => True
  | .imp a b | .iff a b => covers σ a ∧ covers σ b
  | .neg a => covers σ a
  | .all .. | .ex .. => False
  | .ball i t a | .bex i t a => R.le (R.eval σ t) w ∧
      ∀ v, R.le v (R.eval σ t) → covers (set σ i v) a

variable {R w σ} {a : Formula} {u v : D} {Γ : Ctx D} {n : Nat} {τ : Γ.X → Val D}

theorem covers.up (b : R.Basic) (h : covers R u σ a) (e : R.le u v) :
    covers R v σ a := by
  induction a generalizing σ with
  | eq | le => trivial
  | all | ex => contradiction
  | neg a ih => exact ih h
  | imp a c ia ic | iff a c ia ic => exact ⟨ia h.1,ic h.2⟩
  | ball i t a ih | bex i t a ih =>
    exact ⟨b.discrete.trans h.1 e,fun x hx => ih (h.2 x hx)⟩

theorem accurate (b : R.Basic) (ha : a.bounded = true)
    (h : covers R (R.len w) σ a) : clipped R w σ a ↔ R.sat σ a := by
  induction a generalizing σ with
  | eq | le => rfl
  | all | ex => contradiction
  | neg a ih => exact not_congr (ih ha h)
  | imp a c ia ic =>
    simp only [Formula.bounded,Bool.and_eq_true] at ha
    exact imp_congr (ia ha.1 h.1) (ic ha.2 h.2)
  | iff a c ia ic =>
    simp only [Formula.bounded,Bool.and_eq_true] at ha
    exact iff_congr (ia ha.1 h.1) (ic ha.2 h.2)
  | ball i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at ha
    simp only [clipped,Ops.sat,R.eval_set _ _ _ _ ha.1]
    exact ⟨fun g x hx => (ih ha.2 (h.2 x hx)).mp (g x (b.discrete.trans hx h.1) hx),
      fun g x _ hx => (ih ha.2 (h.2 x hx)).mpr (g x hx)⟩
  | bex i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at ha
    simp only [clipped,Ops.sat,R.eval_set _ _ _ _ ha.1]
    exact ⟨fun ⟨x,_,hx,e⟩ => ⟨x,hx,(ih ha.2 (h.2 x hx)).mp e⟩,
      fun ⟨x,hx,e⟩ => ⟨x,b.discrete.trans hx h.1,hx,(ih ha.2 (h.2 x hx)).mpr e⟩⟩

theorem Env.rebound (g : Env R Γ n τ) (ha : arity a ≤ n) (ok : a.bounded = true)
    {f : Fn Γ} (hf : Num R Γ f) :
    Pred R Γ (fun x => clipped R (f x) (τ x) a) := by
  induction a generalizing Γ with
  | eq t s => exact (g.value (Nat.max_le.mp ha).1).eqS (g.value (Nat.max_le.mp ha).2)
  | le t s => exact (g.value (Nat.max_le.mp ha).1).leS (g.value (Nat.max_le.mp ha).2)
  | all | ex => contradiction
  | neg a ih => exact (ih g ha ok hf).neg
  | imp a c ia ic =>
    simp only [Formula.bounded,Bool.and_eq_true] at ok
    exact (ia g (Nat.max_le.mp ha).1 ok.1 hf).imp (ic g (Nat.max_le.mp ha).2 ok.2 hf)
  | iff a c ia ic =>
    simp only [Formula.bounded,Bool.and_eq_true] at ok
    exact (ia g (Nat.max_le.mp ha).1 ok.1 hf).iff (ic g (Nat.max_le.mp ha).2 ok.2 hf)
  | ball i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at ok
    apply hf.sharpAll (F := fun x v => R.le v (R.eval (τ x) t) →
      clipped R (f x) (Semantics.set (τ x) i v) a)
    intro Δ r e y hy
    exact (hy.leS ((g.value (Nat.max_le.mp ha).1).lift e)).imp
      (ih ((g.lift e).set i hy) (Nat.max_le.mp ha).2 ok.2 (hf.lift e))
  | bex i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at ok
    apply hf.sharpEx (F := fun x v => R.le v (R.eval (τ x) t) ∧
      clipped R (f x) (Semantics.set (τ x) i v) a)
    intro Δ r e y hy
    exact (hy.leS ((g.value (Nat.max_le.mp ha).1).lift e)).and
      (ih ((g.lift e).set i hy) (Nat.max_le.mp ha).2 ok.2 (hf.lift e))

end Blocks.Local

