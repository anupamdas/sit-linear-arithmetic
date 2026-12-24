import SIT.Syntax
import SIT.Replay

/-! Unshared Hilbert proofs over a finite relational basis. Predicate letters
    are allowed in logical schemata, but never in the induction scheme. -/
namespace SIT
open Form Replay

/-- Atomic contexts with one designated argument position. -/
inductive Coord where
  | zero
  | succL (y : Nat) | succR (x : Nat)
  | leL (y : Nat) | leR (x : Nat)
  | addL (y z : Nat) | addM (x z : Nat) | addR (x y : Nat)
  | mulL (y z : Nat) | mulM (x z : Nat) | mulR (x y : Nat)
  deriving DecidableEq

def Coord.fill : Coord → Nat → Atom
  | .zero, t => .zero t
  | .succL y, t => .succ t y
  | .succR x, t => .succ x t
  | .leL y, t => .le t y
  | .leR x, t => .le x t
  | .addL y z, t => .add t y z
  | .addM x z, t => .add x t z
  | .addR x y, t => .add x y t
  | .mulL y z, t => .mul t y z
  | .mulM x z, t => .mul x t z
  | .mulR x y, t => .mul x y t

inductive Ax (b : List Fm) (P : Type) : Form P → Prop where
  | k (A B) : Ax b P (imp A (imp B A))
  | s (A B C) : Ax b P (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  | cl (A B) : Ax b P (imp (imp (neg A) (neg B)) (imp B A))
  | iL (A B) : Ax b P (imp (iff A B) (imp A B))
  | iR (A B) : Ax b P (imp (iff A B) (imp B A))
  | iI (A B) : Ax b P (imp (imp A B) (imp (imp B A) (iff A B)))
  | dist (x A B) : Ax b P (imp (all x (imp A B)) (imp (all x A) (all x B)))
  | t (x A) : Ax b P (imp (all x A) A)
  | four (x A) : Ax b P (imp (all x A) (all x (all x A)))
  | comm (x y A) : Ax b P (imp (all x (all y A)) (all y (all x A)))
  | five (x A) : Ax b P (imp (neg (all x A)) (all x (neg (all x A))))
  | eqRefl (x) : Ax b P (eq x x)
  | eqSymm (x y) : Ax b P (imp (eq x y) (eq y x))
  | eqTrans (x y z) : Ax b P (imp (eq x y) (imp (eq y z) (eq x z)))
  | den (x y) (h : x ≠ y) : Ax b P (ex x (eq x y))
  | ax12 (x y A) : Ax b P (imp (eq x y) (imp (all y A) (all x (imp (eq x y) A))))
  | congr (c : Coord) (x y) :
    Ax b P (imp (eq x y) (imp (atom (c.fill x)) (atom (c.fill y))))
  | holeCong (i : P) (x y) : Ax b P (imp (eq x y) (imp (hole i x) (hole i y)))
  | atomVac (a : Atom) (x : Nat) (h : x ∉ a.vars) : Ax b P (imp (atom a) (all x (atom a)))
  | holeVac (i : P) (x w : Nat) (h : w ≠ x) : Ax b P (imp (hole i x) (all w (hole i x)))
  | bd (x y A) (h : x ≠ y) : Ax b P (iff (Form.bd x y A) (all x (imp (atom (.le x y)) A)))
  | basic (a : Fm) (h : a ∈ b) : Ax b P a.embed
  | ind (a : Fm) (hb : a.bounded = true) (hf : 1 ∉ a.vars) : Ax b P a.inductionAx.embed

def H (b : List Fm) (P : Type) : Calculus (Form P) Nat :=
  ⟨Ax b P, imp, all, fun h => Form.imp.inj h⟩

variable {P : Type} {b : List Fm} {A B : Form P}

def weight (a : Form P) := a.len + 1

def Provable (b : List Fm) (a : Form P) : Prop :=
  ∃ p, Derivation (H b P) [] (p ++ [a])

theorem Provable.ax (h : Ax b P A) : Provable b A :=
  ⟨[], Derivation.single (.ax h)⟩

theorem Provable.mp (h : Provable b (A.imp B)) (ha : Provable b A) : Provable b B := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := ha
  refine ⟨_, (hp.append_independent hq).snoc (.mp (a := A) (by simp) ?_)⟩
  simp [H]

theorem Provable.gen (x : Nat) (h : Provable b A) : Provable b (all x A) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_, hp.snoc (.gen x (a := A) (by simp))⟩

end SIT
