import Std
import SIT.Logic

/-!
Relational syntax. A template may have unary predicate letters of type P.
Taking P = Empty gives the original language. Individual terms are variables.
-/

namespace SIT

inductive Atom where
  | eq (x y : Nat)
  | zero (x : Nat)
  | succ (x y : Nat)
  | add (x y z : Nat)
  | mul (x y z : Nat)
  | le (x y : Nat)
  deriving DecidableEq, Repr

inductive Form (P : Type) where
  | atom (a : Atom)
  | hole (i : P) (x : Nat)
  | imp (a b : Form P)
  | neg (a : Form P)
  | iff (a b : Form P)
  | all (x : Nat) (a : Form P)
  | bd (x y : Nat) (a : Form P)
  deriving DecidableEq, Repr

abbrev Fm := Form Empty

def Atom.vars : Atom → List Nat
  | .zero x => [x]
  | .eq x y | .succ x y | .le x y => [x,y]
  | .add x y z | .mul x y z => [x,y,z]

def varLen (x : Nat) := x + 1

def Atom.len (a : Atom) := 1 + (a.vars.map varLen).sum

namespace Form
variable {P R : Type}

def eq (x y : Nat) : Form P := .atom (.eq x y)
def conj (a b : Form P) := neg (imp a (neg b))
def ex (x : Nat) (a : Form P) := neg (all x (neg a))
def bot : Form P := neg (all 0 (eq 0 0))

def len : Form P → Nat
  | .atom a => a.len
  | .hole _ x => 1 + varLen x
  | .imp a b | .iff a b => 1 + a.len + b.len
  | .neg a => 1 + a.len
  | .all x a => 1 + varLen x + a.len
  | .bd x y a => 1 + varLen x + varLen y + a.len

def subst (f : P → Nat → Form R) : Form P → Form R
  | .atom a => .atom a
  | .hole i x => f i x
  | .imp a b => .imp (a.subst f) (b.subst f)
  | .neg a => .neg (a.subst f)
  | .iff a b => .iff (a.subst f) (b.subst f)
  | .all x a => .all x (a.subst f)
  | .bd x y a => .bd x y (a.subst f)

def embed (a : Fm) : Form P := a.subst (fun i => nomatch i)

@[simp] theorem subst_embed (f : P → Nat → Form R) (a : Fm) :
    (a.embed : Form P).subst f = a.embed := by
  unfold embed
  induction a with
  | hole i => cases i
  | _ => simp_all [subst]

@[simp] theorem embed_empty (a : Fm) : (a.embed : Fm) = a := by
  unfold embed
  induction a with
  | hole i => cases i
  | _ => simp_all [subst]

def bounded : Form P → Bool
  | .atom _ => true
  | .hole .. | .all .. => false
  | .imp a b | .iff a b => a.bounded && b.bounded
  | .neg a => a.bounded
  | .bd x y a => (x != y) && a.bounded

def vars : Form P → List Nat
  | .atom a => a.vars
  | .hole _ x => [x]
  | .imp a b | .iff a b => a.vars ++ b.vars
  | .neg a => a.vars
  | .all x a => x :: a.vars
  | .bd x y a => x :: y :: a.vars

def inductionAx (b : Fm) : Fm :=
  imp (conj (all 0 (imp (.atom (.zero 0)) b))
    (all 1 (imp (all 0 (imp (eq 0 1) b)) (all 0 (imp (.atom (.succ 1 0)) b)))))
    (all 0 b)

end Form

def fol (P : Type) : Logic (Form P) := ⟨.imp, .all, Form.eq, .neg⟩

end SIT
