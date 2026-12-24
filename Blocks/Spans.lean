import Blocks.DirectoryTest
import SIT.SharpGuardWord

/-!
# Literal comparisons and formula intervals

Spans use absolute token positions in the original word. A width is
always checked before comparing token by token. Only fixed patterns
are recursed over externally.
-/

namespace Blocks.Parser
open SIT SIT.Words SIT.ModelSchema
variable {L : Language}

structure Span (L : Language) where
  start : L.N
  stop : L.N

namespace Span
variable (u : Span L)
def nonempty := L.lt u.start u.stop
def tail : Span L := ⟨L.succ u.start,u.stop⟩
def first (p : L.N) (d : Tok) := L.token p u.start d
def size (i : L.N) := L.eq (L.add u.start i) u.stop
def split (p : L.N) (k : Span L → Span L → L.B) :=
  L.between p u.start u.stop (fun i => k ⟨u.start,i⟩ ⟨i,u.stop⟩)
def part (p : L.N) (k : Span L → L.B) :=
  L.between p u.start u.stop fun i =>
  L.between p i u.stop fun j => k ⟨i,j⟩
def eqSize (v : Span L) :=
  L.eq (L.add u.stop v.start) (L.add v.stop u.start)
def same (p : L.N) (v : Span L) :=
  L.both (u.eqSize v) (L.before p u.stop fun j =>
    L.imp (L.lt (L.add u.start j) u.stop)
      (L.sameDigit p (L.add u.start j) p (L.add v.start j)))

def spells (p a : L.N) :=
  L.up p u.stop fun m =>
    L.allOf [u.size m,L.hasLength a m,L.before p m fun i =>
      L.sameDigit p (L.add u.start i) a i]

def name (p : L.N) :=
  L.inside p u.stop fun i =>
    L.allOf [L.eq (L.succ i) u.stop,L.le u.start i,
      L.token p i .v,L.window p u.start i (fun j => L.token p j .tick)]

def head (p : L.N) :=
  L.up p (L.num 12) fun d =>
    L.both (L.le (L.num 2) d) (L.nibble p u.start d)

/-- Literal tokens with consecutive offsets are compared pointwise. -/
def literal (p : L.N) (ts : List Tok) :=
  L.both (u.size (L.num ts.length))
    (L.every ts.zipIdx fun it => L.token p (L.offset u.start it.2) it.1)

def expr (p : L.N) (ρ : Nat → Span L) : ModelSchema.Expr → Span L → L.B
  | .arg i, v => v.same p (ρ i)
  | .lit ts, v => v.literal p ts
  | .tag d a, v => L.allOf [v.nonempty,v.first p d,expr p ρ a v.tail]
  | .cat a b, v => v.split p (fun x y => L.both (expr p ρ a x) (expr p ρ b y))

def distinctBounds (p : L.N) :=
  L.window p u.start u.stop fun i =>
    L.imp (L.token p i .bd)
      (L.between p (L.succ i) u.stop fun j =>
       L.between p j u.stop fun k =>
        let x : Span L := ⟨L.succ i,j⟩
        let y : Span L := ⟨j,k⟩
        L.allOf [x.name p,y.name p,L.neg (x.eqSize y)])

def noOne (p : L.N) :=
  L.window p u.start u.stop fun i =>
    L.imp (L.allOf [L.lt (L.succ i) u.stop,L.token p i .tick,L.token p (L.succ i) .v])
      (L.between p u.start i fun j => L.both (L.eq (L.succ j) i) (L.token p j .tick))

end Span

namespace Region
variable (r : Region L)

def balance (u : Span L) (k : L.N → L.N → L.B) :=
  L.up r.p r.m fun x =>
  L.up r.p r.m fun y =>
  L.up r.p r.m fun z =>
    L.allOf [r.diff .branch u.start u.stop x,r.diff .extra u.start u.stop y,
      r.diff .leaf u.start u.stop z,k (L.add x y) z]

def form (u : Span L) :=
  L.allOf [u.nonempty,u.head r.p,
    r.balance u (fun x y => L.eq (L.succ x) y),
    L.window r.p u.start u.stop fun j =>
      r.balance ⟨u.start,j⟩ (fun x y => L.le y x)]

end Region
end Blocks.Parser

