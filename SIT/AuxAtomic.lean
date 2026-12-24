import SIT.AuxWorld
import SIT.Semantics

/-!
# Atomic congruence in canonical worlds

A simultaneous change of representatives is decomposed into the actual
one-coordinate axioms of the Hilbert calculus. Equality itself uses the
symmetry and transitivity axioms. The renaming need not be injective.
-/

namespace SIT.Aux
variable {P : Type}

def rename (f : Nat → Nat) : Atom → Atom
  | .eq x y => .eq (f x) (f y)
  | .zero x => .zero (f x)
  | .succ x y => .succ (f x) (f y)
  | .add x y z => .add (f x) (f y) (f z)
  | .mul x y z => .mul (f x) (f y) (f z)
  | .le x y => .le (f x) (f y)

theorem vars_rename (a : Atom) (f : Nat → Nat) :
    (rename f a).vars = a.vars.map f := by
  cases a <;> rfl

theorem atomic_rename {D : Type} (M : Semantics.Str D) (σ : Semantics.Val D)
    (a : Atom) (f : Nat → Nat) :
    M.atomic σ (rename f a) ↔ M.atomic (fun i => σ (f i)) a := by
  cases a <;> rfl

variable {b : List Fm}

private theorem coord_iff (w : World P b) (c : Coord) {x y : Nat}
    (h : w.holds (Form.eq x y)) :
    w.holds (Form.atom (c.fill y)) ↔ w.holds (Form.atom (c.fill x)) := by
  have h' := w.mp (w.ax (.eqSymm x y)) h
  exact ⟨(w.imp _ _).mp (w.mp (w.ax (.congr c y x)) h'),
    (w.imp _ _).mp (w.mp (w.ax (.congr c x y)) h)⟩

private theorem eq_chain (w : World P b) {x y z : Nat}
    (h : w.holds (Form.eq x y)) (k : w.holds (Form.eq y z)) :
    w.holds (Form.eq x z) :=
  w.mp (w.mp (w.ax (.eqTrans x y z)) h) k

theorem World.rename_iff (w : World P b) (a : Atom) (f : Nat → Nat)
    (hf : ∀ i, w.holds (Form.eq i (f i))) :
    w.holds (Form.atom (rename f a)) ↔ w.holds (Form.atom a) := by
  cases a with
  | eq x y =>
    have hx := w.mp (w.ax (.eqSymm x (f x))) (hf x)
    have hy := w.mp (w.ax (.eqSymm y (f y))) (hf y)
    exact ⟨fun h => eq_chain w (eq_chain w (hf x) h) hy,
      fun h => eq_chain w (eq_chain w hx h) (hf y)⟩
  | zero x => exact coord_iff w .zero (hf x)
  | succ x y =>
    exact (coord_iff w (.succL (f y)) (hf x)).trans (coord_iff w (.succR x) (hf y))
  | le x y =>
    exact (coord_iff w (.leL (f y)) (hf x)).trans (coord_iff w (.leR x) (hf y))
  | add x y z =>
    exact (coord_iff w (.addL (f y) (f z)) (hf x)).trans
      ((coord_iff w (.addM x (f z)) (hf y)).trans (coord_iff w (.addR x y) (hf z)))
  | mul x y z =>
    exact (coord_iff w (.mulL (f y) (f z)) (hf x)).trans
      ((coord_iff w (.mulM x (f z)) (hf y)).trans (coord_iff w (.mulR x y) (hf z)))

end SIT.Aux
