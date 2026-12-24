import Blocks.Supplied

/-!
# A small language for the sharply bounded matrix

Each program in this directory can be read either as a functional
formula or as a relation on an arbitrary system of arithmetic operations.
The former interpretation uses the existing FragBuss syntax. The latter
is direct Lean semantics, including the same range of every binder.
-/

namespace Blocks.Parser
open SIT SIT.FragBuss SIT.Semantics

structure Language where
  N : Type
  B : Type
  zero : N
  one : N
  succ : N → N
  add : N → N → N
  mul : N → N → N
  half : N → N
  len : N → N
  msp : N → N → N
  eq : N → N → B
  le : N → N → B
  neg : B → B
  imp : B → B → B
  iff : B → B → B
  someBit : N → (N → B) → B
  allBits : N → (N → B) → B

namespace Language
variable (L : Language)

def both (p q : L.B) := L.neg (L.imp p (L.neg q))
def either (p q : L.B) := L.imp (L.neg p) q
def lt (a b : L.N) := L.neg (L.le b a)
def ne (a b : L.N) := L.neg (L.eq a b)
def tt := L.eq L.zero L.zero
def ff := L.neg L.tt
def num : Nat → L.N
  | 0 => L.zero
  | n+1 => L.succ (num n)

def every {α : Type} (l : List α) (f : α → L.B) :=
  l.foldr (fun a b => L.both (f a) b) L.tt

def any {α : Type} (l : List α) (f : α → L.B) :=
  l.foldr (fun a b => L.either (f a) b) L.ff

def bit (v i : L.N) :=
  L.eq (L.msp v i) (L.succ (L.add (L.msp v (L.succ i)) (L.msp v (L.succ i))))

def up (p t : L.N) (f : L.N → L.B) :=
  L.someBit p (fun v => L.both (L.le v t) (f v))

def through (p t : L.N) (f : L.N → L.B) :=
  L.allBits p (fun v => L.imp (L.le v t) (f v))

def before (p t : L.N) (f : L.N → L.B) :=
  L.allBits p (fun v => L.imp (L.lt v t) (f v))

def inside (p t : L.N) (f : L.N → L.B) :=
  L.someBit p (fun v => L.both (L.lt v t) (f v))

def window (p a b : L.N) (f : L.N → L.B) :=
  L.before p b (fun i => L.imp (L.le a i) (f i))

def between (p a b : L.N) (f : L.N → L.B) :=
  L.up p b (fun i => L.both (L.le a i) (f i))

end Language

abbrev Small := {a : Formula // OnlyLengths a}
abbrev Query := Nat → Small

/-- The check protects an arbitrary open program against capture.
In a program applied to inputs of the declared scope, its first branch
is always taken. -/
def bind (ex : Bool) (b : Term) (f : Term → Query) : Query :=
  fun n =>
    if h : b.omits n = true then
      let t := f (.var n) (n+1)
      if ex then ⟨.bex n (.len b) t.val,h,rfl,t.property⟩
      else ⟨.ball n (.len b) t.val,h,rfl,t.property⟩
    else ⟨.neg (.eq .zero .zero),trivial⟩

def written : Language where
  N := Term
  B := Query
  zero := .zero
  one := .one
  succ := .succ
  add := .add
  mul := .mul
  half := .half
  len := .len
  msp := .msp
  eq a b _ := ⟨.eq a b,trivial⟩
  le a b _ := ⟨.le a b,trivial⟩
  neg p k := ⟨.neg (p k).val,(p k).property⟩
  imp p q k := ⟨.imp (p k).val (q k).val,(p k).property,(q k).property⟩
  iff p q k := ⟨.iff (p k).val (q k).val,(p k).property,(q k).property⟩
  someBit := bind true
  allBits := bind false

def model {D : Type} (R : Ops D) : Language where
  N := D
  B := Prop
  zero := R.zero
  one := R.one
  succ := R.succ
  add := R.add
  mul := R.mul
  half := R.half
  len := R.len
  msp := R.msp
  eq := Eq
  le := R.le
  neg := Not
  imp p q := p → q
  iff := Iff
  someBit p f := ∃ x, R.le x (R.len p) ∧ f x
  allBits p f := ∀ x, R.le x (R.len p) → f x

def scheme (k : Nat) (b : Query) : Scheme :=
  ⟨k,(b (k+2)).val,(b (k+2)).property⟩

end Blocks.Parser

