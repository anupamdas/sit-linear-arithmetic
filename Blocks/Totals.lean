import Blocks.Rows

/-!
# Local totals for printed prefixes of groups

The 32 temporary chunks hold the running totals, one field for each
piece, through the requested position. Each chunk has at most ell bits,
so its numerical value is at most 2m and the quantifier is sharp. Reads
are permitted to straddle chunk boundaries.
-/

namespace Blocks.Parser
open Blocks.Plain
variable {L : Language}

def push (a : L.N) (f : Nat → L.N) : Nat → L.N
  | 0 => a
  | i+1 => f i

namespace Region
variable (r : Region L)

def chunks : Nat → (Nat → L.N) → ((Nat → L.N) → L.B) → L.B
  | 0, t, f => f t
  | k+1, t, f => L.someBit r.p fun v =>
      L.both (L.le (L.len v) r.ell) (chunks k (push v t) f)

def tupleBit (t : Nat → L.N) (i : L.N) :=
  L.any (List.range 32) fun j =>
    L.inside r.p r.ell fun d =>
      L.both (L.eq i (L.add (L.scale j r.ell) d)) (L.bit (t j) d)

def atTotal (t : Nat → L.N) (j v : L.N) :=
  let w := L.len r.group
  let start := L.mul j w
  L.allOf [L.le (L.add start w) (L.scale 32 r.ell),L.le (L.len v) w,
    L.before r.p w fun k =>
      L.iff (r.tupleBit t (L.add start k)) (L.bit v k)]

def previous (t : Nat → L.N) (j v : L.N) :=
  L.either (L.both (L.eq j L.zero) (L.eq v L.zero))
    (L.inside r.p j fun i => L.both (L.eq (L.succ i) j) (r.atTotal t i v))

def running (c : Channel) (t : Nat → L.N) (start stop answer j : L.N) :=
  let i := L.add start (L.mul j r.h)
  L.imp (L.lt i stop)
    (L.up r.p r.h fun z =>
     L.up r.p r.h fun x =>
     L.up r.p r.group fun y =>
       L.allOf [L.shorter (L.add i r.h) stop (L.add i z),
         r.partialCount c i z x,r.previous t j y,
         r.atTotal t j (L.add y x),
         L.imp (L.le stop (L.add i r.h)) (L.eq answer (L.add y x))])

def groupPrefix (c : Channel) (start stop answer : L.N) :=
  L.allOf [L.le start stop,L.le stop r.m,L.le stop (L.add start r.group),
    L.le answer r.m,
    L.imp (L.eq start stop) (L.eq answer L.zero),
    r.chunks 32 (fun _ => L.zero) fun t =>
      L.before r.p r.group (r.running c t start stop answer)]

end Region
end Blocks.Parser

