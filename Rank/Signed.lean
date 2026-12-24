import Rank.Engine

/-!
# Signed arithmetic for inequalities between model numbers

The embedding is used for ordered ring normalization in the metatheory.
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} 


private def rel (m : Engine) (x y : m.X × m.X) := x.1+y.2 = y.1+x.2

private theorem trans {x y z : m.X × m.X} (a : rel m x y)
    (b : rel m y z) : rel m x z := by
  unfold rel at *
  apply add_right_cancel (b := y.2)
  calc
    _ = x.1+y.2+z.2 := by ac_rfl
    _ = z.1+x.2+y.2 := by rw [a,add_right_comm,b]; ac_rfl

private def eqv (m : Engine) : Setoid (m.X × m.X) :=
  ⟨rel m,fun _ => rfl, fun h => Eq.symm h,fun a b => trans a b⟩

def Z (m : Engine) := Quotient (eqv m)

namespace Z

def pair (x y : m.X) : m.Z := Quotient.mk (eqv m) (x,y)

theorem eq {x y a b : m.X} : pair x y = pair a b ↔ x+b = a+y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[elab_as_elim] theorem ind {p : m.Z → Prop}
    (h : ∀ a b : m.X, p (pair a b)) (x : m.Z) : p x :=
  Quotient.ind (s := eqv m) (fun v => h v.1 v.2) x

def swap (a : m.Z) : m.Z := Quotient.liftOn (s := eqv m) a
  (fun x => pair x.2 x.1) (by
    intro x y r
    apply eq.mpr
    rw [add_comm,add_comm y.2]
    exact Eq.symm r)

def plus (a b : m.Z) : m.Z := Quotient.liftOn₂ (s₁ := eqv m) (s₂ := eqv m) a b
  (fun x y => pair (x.1+y.1) (x.2+y.2)) (by
    intro x y u v e f
    change x.1 + u.2 = u.1 + x.2 at e
    change y.1 + v.2 = v.1 + y.2 at f
    apply eq.mpr
    rw [add_add_add_comm,e,f,add_add_add_comm])

private theorem product {x y : m.X × m.X} (h : rel m x y) (z : m.X × m.X) :
    pair (x.1*z.1+x.2*z.2) (x.1*z.2+x.2*z.1) =
    pair (y.1*z.1+y.2*z.2) (y.1*z.2+y.2*z.1) := by
  apply eq.mpr
  unfold rel at h
  calc
    _ = (x.1+y.2)*z.1 + (y.1+x.2)*z.2 := by ring
    _ = (y.1+x.2)*z.1 + (x.1+y.2)*z.2 := by rw [h]
    _ = _ := by ring

def times (a b : m.Z) : m.Z := Quotient.liftOn₂ (s₁ := eqv m) (s₂ := eqv m) a b
  (fun x y => pair (x.1*y.1+x.2*y.2) (x.1*y.2+x.2*y.1)) (by
    intro x y u v e f
    apply (product e y).trans
    simpa only [mul_comm,add_comm,add_left_comm,add_assoc] using product f u)

instance : Zero m.Z := ⟨pair 0 0⟩
instance : One m.Z := ⟨pair 1 0⟩
instance : Neg m.Z := ⟨swap⟩
instance : Add m.Z := ⟨plus⟩
instance : Mul m.Z := ⟨times⟩

theorem zap : (0 : m.Z) = pair 0 0 := rfl
theorem unit : (1 : m.Z) = pair 1 0 := rfl
theorem neg (a b : m.X) : -pair a b = pair b a := rfl
theorem add (a b c d : m.X) : pair a b + pair c d = pair (a+c) (b+d) := rfl
theorem mul (a b c d : m.X) : pair a b * pair c d = pair (a*c+b*d) (a*d+b*c) := rfl

instance : CommRing m.Z where
  add_zero := by intro a; induction a using ind; rw [zap,add,eq]; ring
  zero_add := by intro a; induction a using ind; rw [zap,add,eq]; ring
  zero_mul := by intro a; induction a using ind; rw [zap,mul,eq]; ring
  mul_zero := by intro a; induction a using ind; rw [zap,mul,eq]; ring
  one_mul := by intro a; induction a using ind; rw [unit,mul,eq]; ring
  mul_one := by intro a; induction a using ind; rw [unit,mul,eq]; ring
  neg_add_cancel := by intro a; induction a using ind; rw [zap,neg,add,eq]; ring
  add_comm := by
    intro a b; induction a using ind; induction b using ind
    rw [add,add,eq]; ring
  mul_comm := by
    intro a b; induction a using ind; induction b using ind
    rw [mul,mul,eq]; ring
  add_assoc := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind
    simp only [add,eq]; ring
  mul_assoc := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind
    simp only [mul,eq]; ring
  left_distrib := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind
    simp only [mul,add,eq]; ring
  right_distrib := by
    intro a b c; induction a using ind; induction b using ind; induction c using ind
    simp only [mul,add,eq]; ring
  nsmul := nsmulRec
  zsmul := zsmulRec

end Z


end
end Rank.Engine

