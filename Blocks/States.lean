import Blocks.Heads

/-!
# Rank thresholds on the heads of the actual formula words

At a head i the two bits for index k mean that the positive and
negative ranks are at most k. Failure makes both false for every k.
A failed matrix is still a perfectly good formula. At an instruction
the state of the body is used, skipping the literal guard.
-/

namespace Blocks.Parser.Region
open SIT SIT.Words
variable {L : Language} (r : Region L) (U : Theory)

def flag (p : Bool) (k : Nat) (i : L.N) := L.bit (r.state p k) i

def flags (i : L.N) (meaning : Bool → Nat → L.B) :=
  L.every (List.range (U.level+1)) fun k =>
    L.every [true,false] fun s => L.iff (r.flag s k i) (meaning s k)

def blank (i : L.N) := r.flags U i (fun _ _ => L.ff)

def arrowState (x y : Span L) (s : Bool) (k : Nat) :=
  L.both (r.flag (!s) k x.start) (r.flag s k y.start)

def binary (u : Span L) :=
  u.tail.split r.p fun x y =>
    L.allOf [r.form x,r.form y,
      L.either
        (L.both (u.first r.p .imp) (r.flags U u.start (r.arrowState x y)))
        (L.both (u.first r.p .iff)
          (r.flags U u.start fun s k =>
            L.both (r.arrowState x y s k) (r.arrowState y x s k)))]

def bindState (x b : Span L) (s : Bool) (k : Nat) :=
  L.both (b.first r.p .imp)
    (b.tail.split r.p fun g d =>
      L.allOf [r.form g,r.form d,g.guard r.p x,r.flag s k d.start])

def quantifier (u : Span L) :=
  L.both (u.first r.p .all)
    (u.tail.split r.p fun x b =>
      L.allOf [x.name r.p,r.form b,r.flags U u.start (r.bindState x b)])

def boundState (x y d : Span L) (s : Bool) (k : Nat) :=
  let j := if s then k-1 else k
  if j = 0 then L.ff else
    L.both (L.neg (x.eqSize y)) (r.flag false j d.start)

def bounded (u : Span L) :=
  L.both (u.first r.p .bd)
    (u.tail.split r.p fun x v =>
      v.split r.p fun y d =>
        L.allOf [x.name r.p,y.name r.p,r.form d,r.flags U u.start (r.boundState x y d)])

def atom (u : Span L) :=
  L.both (r.flags U u.start (fun _ _ => L.tt))
    (L.oneOf [
      L.both (u.first r.p .zero) (u.tail.name r.p),
      L.both (L.any [Tok.eq,.succ,.le] (u.first r.p))
        (u.tail.split r.p fun x y => L.both (x.name r.p) (y.name r.p)),
      L.both (L.any [Tok.add,.mul] (u.first r.p))
        (u.tail.split r.p fun x w => w.split r.p fun y z =>
          L.allOf [x.name r.p,y.name r.p,z.name r.p])])

def negative (u : Span L) :=
  L.allOf [u.first r.p .neg, r.form u.tail, r.flags U u.start fun s k =>
    r.flag (!s) k u.tail.start]

def typed (u : Span L) :=
  L.oneOf [r.atom U u,r.negative U u,r.binary U u,r.quantifier U u,r.bounded U u]

def node (i stop : L.N) :=
  let head := (Span.head (L := L) ⟨i,stop⟩ r.p)
  L.both
    (L.imp head (L.between r.p i stop fun j =>
      L.both (r.form ⟨i,j⟩) (r.typed U ⟨i,j⟩)))
    (L.imp (L.neg head) (r.blank U i))

def parsed (u : Span L) :=
  L.both (r.form u) (L.window r.p u.start u.stop fun i => r.node U i u.stop)

def matrix (u : Span L) :=
  L.allOf [r.form u,r.flag true U.level u.start,
    u.distinctBounds r.p,u.noOne r.p]

end Blocks.Parser.Region

