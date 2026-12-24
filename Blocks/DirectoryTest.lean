import Blocks.Totals

/-!
# Page and group suffix counts

Unused bits are zero, including any overhang at the end of the tape.
The same routines handle all four channels.
-/

namespace Blocks.Parser.Region
open Blocks.Plain
variable {L : Language} (r : Region L)

def place (i : L.N) := L.add r.base (L.scale 8 i)
def cell (t i v : L.N) :=
  L.both (L.le v r.m) (L.read r.p t (r.place i) r.width v)

def nextPage (c : Channel) (i v : L.N) :=
  let j := L.add i r.page
  L.both (L.imp (L.le r.m j) (L.eq v L.zero))
    (L.imp (L.lt j r.m) (r.cell (r.pages c) j v))

def nextGroup (c : Channel) (i v : L.N) :=
  let j := L.add i r.group
  let done := L.either (L.le r.m j) (L.multiple r.p j r.page)
  L.both (L.imp done (L.eq v L.zero))
    (L.imp (L.neg done) (r.cell (r.groups c) j v))

def groupOK (c : Channel) (i : L.N) :=
  L.up r.p r.m fun j =>
  L.up r.p r.m fun x =>
  L.up r.p r.m fun y =>
    L.allOf [L.shorter (L.add i r.group) r.m j,
      r.groupPrefix c i j x, r.nextGroup c i y,
      r.cell (r.groups c) i (L.add x y)]

def pageOK (c : Channel) (i : L.N) :=
  L.up r.p r.m fun x =>
  L.up r.p r.m fun y =>
    L.allOf [r.cell (r.groups c) i x, r.nextPage c i y,
      r.cell (r.pages c) i (L.add x y)]

def levelOK (t d : L.N) (test : L.N → L.B) :=
  L.both
    (L.before r.p r.m fun i =>
      L.imp (L.multiple r.p i d)
        (L.both (L.le (L.add (r.place i) r.width) (L.add r.base (L.scale 16 r.m)))
          (test i)))
    (r.cleanTape t fun b =>
      L.inside r.p r.m fun i =>
        L.allOf [L.multiple r.p i d,L.le (r.place i) b,L.lt b (L.add (r.place i) r.width)])

def counters (c : Channel) :=
  L.allOf [r.tableOK c,r.levelOK (r.groups c) r.group (r.groupOK c),
    r.levelOK (r.pages c) r.page (r.pageOK c)]

def counter (c : Channel) (i v : L.N) :=
  L.either (L.both (L.eq i r.m) (L.eq v L.zero))
    (L.both (L.lt i r.m)
      (L.up r.p i fun j =>
       L.up r.p i fun k =>
       L.up r.p r.m fun x =>
       L.up r.p r.m fun y =>
       L.up r.p r.m fun z =>
        L.allOf [L.gridPoint r.p i r.group j,L.gridPoint r.p i r.page k,
          r.cell (r.groups c) j x,r.nextPage c k y,r.groupPrefix c j i z,
          L.eq (L.add v z) (L.add x y)]))

/-- Convert an absolute cut to a relative position for the tables. -/
def count (c : Channel) (cut v : L.N) :=
  L.up r.p r.m (fun i => L.both (L.eq (L.add r.b i) cut) (r.counter c i v))

def diff (c : Channel) (a b v : L.N) :=
  L.up r.p r.m (fun x => L.both (r.count c b x) (r.count c a (L.add v x)))

end Blocks.Parser.Region

