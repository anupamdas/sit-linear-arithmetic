import SIT.Arithmetic
namespace SIT.Semantics
structure Str (D : Type) where
  zero : D → Prop
  succ : D → D → Prop
  add : D → D → D → Prop
  mul : D → D → D → Prop
  le : D → D → Prop

abbrev Val (D : Type) := Nat → D
variable {D : Type}
def set (σ : Val D) (i : Nat) (d : D) : Val D := fun j => if j = i then d else σ j

@[simp] theorem set_self (σ : Val D) (i : Nat) (d : D) : set σ i d i = d := by simp [set]
@[simp] theorem set_other {j i : Nat} (h : j ≠ i) (σ : Val D) (d : D) :
    set σ i d j = σ j := by simp [set,h]

namespace Str
variable (M : Str D)
def atomic (σ : Val D) : Atom → Prop
  | .eq x y => σ x = σ y
  | .zero x => M.zero (σ x)
  | .succ x y => M.succ (σ x) (σ y)
  | .add x y z => M.add (σ x) (σ y) (σ z)
  | .mul x y z => M.mul (σ x) (σ y) (σ z)
  | .le x y => M.le (σ x) (σ y)
def sat (σ : Val D) : Fm → Prop
  | .atom a => M.atomic σ a
  | .hole i _ => nomatch i
  | .imp a b => sat σ a → sat σ b
  | .neg a => ¬ sat σ a
  | .iff a b => sat σ a ↔ sat σ b
  | .all x a => ∀ n, sat (set σ x n) a
  | .bd x y a => ∀ n, M.le n (set σ x n y) → sat (set σ x n) a

def Valid (a : Fm) : Prop := ∀ σ, M.sat σ a

theorem sat_conj (σ : Val D) (a b : Fm) :
    M.sat σ (Form.conj a b) ↔ M.sat σ a ∧ M.sat σ b := by
  classical
  simp [Form.conj, sat]

theorem sat_ex (σ : Val D) (x : Nat) (a : Fm) :
    M.sat σ (Form.ex x a) ↔ ∃ n, M.sat (set σ x n) a := by
  classical
  simp [Form.ex, sat]

def Models (b : List Fm) := ∀ a ∈ b, M.Valid a
def Induction := ∀ a : Fm, a.bounded = true → 1 ∉ a.vars → M.Valid a.inductionAx

end Str
end SIT.Semantics
