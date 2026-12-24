import Blocks.Language
import Blocks.Channels

/-!
# Printed positions, small fields and the allocation of witness variables

All endpoints are cuts. A block starting at b occupies m tokens and
its part of each rank tape starts at bit 32b. Coordinates used inside
the block are relative to b, with the exception of the printed lines
and formula occurrences which are compared by absolute endpoints.
-/

namespace Blocks.Parser
open SIT SIT.FragBuss SIT.Words Blocks.Plain

inductive Theory where
  | pind
  | ind (level : Nat)
  deriving DecidableEq

def Theory.level : Theory → Nat
  | .pind => 0
  | .ind i => i

def Theory.count (U : Theory) := 13+2*(U.level+1)

def channelID : Channel → Nat
  | .branch => 0
  | .extra => 1
  | .leaf => 2
  | .line => 3

def channels := [Channel.branch,.extra,.leaf,.line]

structure Input (L : Language) where
  p : L.N
  a : L.N
  tapes : Nat → L.N

namespace Input
variable {L : Language} (x : Input L)

def mask := x.tapes 0
def table (c : Channel) := x.tapes (1+3*channelID c)
def groups (c : Channel) := x.tapes (2+3*channelID c)
def pages (c : Channel) := x.tapes (3+3*channelID c)
def state (plus : Bool) (k : Nat) := x.tapes (13+2*k+(!plus).toNat)

theorem table_below (U : Theory) (c : Channel) :
    3+3*channelID c < U.count := by cases c <;> simp [Theory.count,channelID] <;> omega

theorem state_below (U : Theory) (s : Bool) (k : Nat) (h : k ≤ U.level) :
    13+2*k+(!s).toNat < U.count := by
  cases s <;> simp [Theory.count] <;> omega

end Input

def onVars (U : Theory) : Input written :=
  ⟨Term.var 0,Term.var 1,fun i => if i < U.count then Term.var (i+2) else Term.zero⟩

def onValues (U : Theory) {D : Type} (R : Ops D) (σ : Semantics.Val D) : Input (model R) :=
  ⟨σ 0,σ 1,fun i => if i < U.count then σ (i+2) else R.zero⟩

namespace Language
variable (L : Language)

def allOf (l : List L.B) := L.every l id
def oneOf (l : List L.B) := L.any l id
def scale (k : Nat) (i : L.N) := L.mul (L.num k) i
def offset (i : L.N) (k : Nat) := L.add i (L.num k)
def nibble (p i d : L.N) :=
  L.eq (L.msp p (L.scale 4 i)) (L.add d (L.scale 16 (L.msp p (L.scale 4 (L.succ i)))))
def token (p i : L.N) (d : Tok) := L.nibble p i (L.num (digit d))
def hasLength (p n : L.N) := L.eq (L.len p) (L.succ (L.scale 4 n))
def digitRange (d : L.N) := L.le d (L.num 13)
def sameDigit (x i y j : L.N) :=
  L.eq (L.add (L.msp x (L.scale 4 i)) (L.scale 16 (L.msp y (L.scale 4 (L.succ j)))))
       (L.add (L.msp y (L.scale 4 j)) (L.scale 16 (L.msp x (L.scale 4 (L.succ i)))))

/-- The result of a read is small. The bit address need not be. -/
def read (p v i w r : L.N) :=
  L.both (L.le (L.len r) w)
    (L.before p w (fun j => L.iff (L.bit v (L.add i j)) (L.bit r j)))

def multiple (p i w : L.N) :=
  L.up p i (fun j => L.eq i (L.mul j w))

def ceilMultiple (p target w value : L.N) :=
  L.allOf [L.multiple p value w,L.le target value,L.lt value (L.add target w)]

def gridPoint (p i w j : L.N) :=
  L.allOf [L.multiple p j w,L.le j i,L.lt i (L.add j w)]

def boundary (j v : L.N) :=
  L.both (L.eq (L.len v) j) (L.eq (L.len (L.succ v)) (L.succ j))

def cantor (x y : L.N) :=
  let s := L.add x y
  L.add (L.half (L.mul s (L.succ s))) y

def shorter (a b c : L.N) :=
  L.either (L.both (L.le a b) (L.eq a c)) (L.both (L.le b a) (L.eq b c))

def occurs (c : Channel) (d : L.N) :=
  let hits := match c with
    | .branch => [2,4,5,6,7,8,10,11,12]
    | .extra => [5,6,12]
    | .leaf => [1]
    | .line => [13]
  L.any hits (fun i => L.eq d (L.num i))

def increment (c : Channel) (d i j : L.N) :=
  L.both (L.imp (L.occurs c d) (L.eq j (L.succ i)))
    (L.imp (L.neg (L.occurs c d)) (L.eq j i))

end Language

structure Region (L : Language) extends Input L where
  b : L.N
  m : L.N
  h : L.N
  group : L.N
  page : L.N

namespace Region
variable {L : Language} (r : Region L)

def top := L.add r.b r.m
def ell := L.len r.m
def base := L.scale 32 r.b
def stop := L.scale 32 r.top
def width := L.offset r.ell 3
def localWidth := L.succ (L.len (L.succ (L.scale 3 r.h)))

def shape :=
  L.allOf [
    L.le (L.num 3) r.m,
    L.either (L.both (L.eq r.h L.one) (L.le (L.len r.ell) (L.num 6)))
      (L.both (L.lt L.one r.h) (L.eq (L.offset r.h 5) (L.len r.ell))),
    L.ceilMultiple r.p r.width r.h r.group,
    L.up r.p r.m (fun v => L.both (L.boundary (L.half r.ell) v)
      (L.ceilMultiple r.p (L.succ v) r.group r.page))]

def piece (i : L.N) := L.both (L.lt i r.m) (L.multiple r.p i r.h)

def fill (i u : L.N) :=
  L.shorter (L.add i r.h) r.m (L.add i u)

/-- Reverse the occupied slice and pad the right end by ticks. -/
def recent (i j d : L.N) :=
  L.both (L.digitRange d) (L.up r.p r.h (fun u =>
    L.both (r.fill i u) (L.either
      (L.both (L.le u j) (L.eq d L.zero))
      (L.inside r.p u (fun k => L.both (L.eq (L.succ (L.add k j)) u)
        (L.nibble r.p (L.add r.b (L.add i k)) d))))))

end Region
end Blocks.Parser

