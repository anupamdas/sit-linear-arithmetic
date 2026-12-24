import Std

namespace SIT

/-- The fragment of formula formation used by the predicate translation. -/
structure Logic (F : Type) where
  imp : F → F → F
  all : Nat → F → F
  eq : Nat → Nat → F
  neg : F → F

namespace Logic

variable {F : Type} (L : Logic F)

/-- Universal closure over the listed variables, outermost first. -/
def «prefix» (W : List Nat) (A : F) : F :=
  W.foldr L.all A

/-- A variable argument is passed through an equality guard unless it
    already is the distinguished variable. -/
def atVar (v : Nat) (A : F) (t : Nat) : F :=
  if t = v then A else L.all v (L.imp (L.eq v t) A)

/-- Replacement of an atomic unary predicate in a fixed proof. -/
def slot (W : List Nat) (v : Nat) (A : F) (t : Nat) : F :=
  L.atVar v (L.prefix W A) t

end Logic
end SIT
