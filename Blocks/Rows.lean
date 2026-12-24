import Blocks.Inputs

/-!
# Key computation and the four local count tables

The short trace is separately quantified at each use. A field of the
local table is read by address, both when checking its recurrence and
when computing a prefix of an actual group.
-/

namespace Blocks.Parser.Region
open Blocks.Plain
variable {L : Language} (r : Region L)

/-- At depth j the exponent is recovered as v+1 = 2^j.
The initial zero field is included. -/
def keyAt (t j x : L.N) :=
  L.up r.p r.m (fun v =>
    L.both (L.boundary j v)
      (L.read r.p t (L.scale 6 v) (L.scale 6 (L.succ v)) x))

def keyStep (i t j : L.N) :=
  L.up r.p r.m fun x =>
    L.up r.p (L.num 13) fun d =>
      L.allOf [r.keyAt t j x,r.recent i j d,
        r.keyAt t (L.succ j) (L.cantor x (L.offset d 16))]

def key (i k : L.N) :=
  L.someBit r.p fun t =>
    L.allOf [L.le (L.len t) r.ell, r.keyAt t L.zero L.zero,
      L.before r.p r.h (r.keyStep i t),r.keyAt t r.h k]

def address (k j : L.N) :=
  L.add r.base (L.mul r.localWidth (L.cantor k j))

def dictionary (c : Channel) (k j value : L.N) :=
  L.read r.p (r.table c) (r.address k j) r.localWidth value

def rowStep (c : Channel) (i k j : L.N) :=
  L.up r.p (L.num 13) fun d =>
    L.up r.p j fun x =>
      L.up r.p (L.succ j) fun y =>
        L.allOf [r.recent i j d,r.dictionary c k j x,
          r.dictionary c k (L.succ j) y,L.increment c d x y]

def row (c : Channel) (i : L.N) :=
  L.up r.p r.m fun k =>
    L.allOf [r.key i k,
      L.le (L.add (r.address k r.h) r.localWidth) (L.add r.base r.m),
      r.dictionary c k L.zero L.zero, L.before r.p r.h (r.rowStep c i k)]

def uses (k j b : L.N) :=
  L.both (L.le (r.address k j) b)
    (L.lt b (L.add (r.address k j) r.localWidth))

def inRow (b : L.N) :=
  L.inside r.p r.m fun i =>
    L.up r.p r.m fun k =>
      L.allOf [r.piece i,r.key i k,L.up r.p r.h fun j => r.uses k j b]

def cleanTape (t : L.N) (valid : L.N → L.B) :=
  L.allBits t fun b =>
    L.imp (L.allOf [L.le r.base b,L.lt b r.stop,L.bit t b]) (valid b)

def tableOK (c : Channel) :=
  L.both
    (L.imp (L.lt L.one r.h)
      (L.before r.p r.m (fun i => L.imp (r.piece i) (r.row c i))))
    (r.cleanTape (r.table c) (fun b => L.both (L.lt L.one r.h) (r.inRow b)))

/-- Count the first z printed tokens at i. A reversed suffix of the
occupied slice is removed from its total. -/
def partialCount (c : Channel) (i z x : L.N) :=
  L.either
    (L.allOf [L.eq r.h L.one,L.eq z L.one,
       L.up r.p (L.num 13) fun d =>
         L.both (L.nibble r.p (L.add r.b i) d) (L.increment c d L.zero x)])
    (L.both (L.lt L.one r.h)
      (L.up r.p r.m fun k =>
       L.up r.p r.h fun u =>
       L.up r.p r.h fun j =>
       L.up r.p r.h fun y =>
        L.allOf [r.key i k,r.fill i u,L.eq (L.add z j) u,
          r.dictionary c k j y,r.dictionary c k u (L.add x y)]))

end Blocks.Parser.Region

