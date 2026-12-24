import Blocks.Lines

/-!
# The bounded functional checker on the original pair p,a

The only large existential witnesses are the mask, the rank tapes and
the syntactic state planes. A block is checked at its last separator.
Its beginning is recovered as the next position after the preceding
marked separator, or zero in the first block. No premise names a block
that is not present in the raw input.
-/

namespace Blocks.Parser
open SIT SIT.Words SIT.FragBuss SIT.Semantics
variable {L : Language}

namespace Input
variable (x : Input L)

def firstInBlock (i : L.N) :=
  L.either (L.eq i L.zero)
    (L.inside x.p i fun j => L.both (L.eq (L.succ j) i) (x.marks j))

def sizeLimits (U : Theory) (n : L.N) :=
  L.allOf [
    L.le (L.len x.mask) n,
    L.every channels fun c =>
      L.every [x.table c,x.groups c,x.pages c] (fun t => L.le (L.len t) (L.scale 32 n)),
    L.every (List.range (U.level+1)) fun i =>
      L.every [true,false] fun s => L.le (L.len (x.state s i)) n]

def ending (U : Theory) (i : L.N) :=
  L.up x.p i fun b =>
  L.up x.p (L.succ i) fun m =>
    L.allOf [L.token x.p i .sep,x.firstInBlock b,
      L.window x.p b i (fun j => L.neg (x.marks j)),
      L.eq (L.add b m) (L.succ i),
      L.someBit x.p fun h => L.someBit x.p fun g => L.someBit x.p fun d =>
        Region.ok ⟨x,b,m,h,g,d⟩ U]

def last (n : L.N) :=
  L.inside x.p n fun i =>
    L.allOf [L.eq (L.succ i) n, x.marks i,
      L.inside x.p i fun j =>
        L.both (x.line ⟨j,i⟩) (Span.spells (L := L) ⟨j,i⟩ x.p x.a)]

def scan (U : Theory) (n : L.N) :=
  L.before x.p n fun i =>
    L.both (L.up x.p (L.num 13) (L.nibble x.p i))
      (L.imp (x.marks i) (x.ending U i))

def proof (U : Theory) :=
  L.someBit x.p fun n =>
    L.allOf [L.hasLength x.p n,L.le (L.num 3) n,
      x.sizeLimits U n,x.last n,x.scan U n]

end Input

def checker (U : Theory) := scheme U.count ((onVars U).proof U)

def functional (U : Theory) : Formula := (checker U).formula

theorem bounded (U : Theory) : (functional U).bounded = true :=
  (checker U).bounded

theorem represents (U : Theory) : ∃ t : Graph.Test, Reads (functional U) t.check :=
  (checker U).presentation

/-- Relational compilation is needed only for the final printed
sentences. Its specification covers every assignment in every common
basic model. The functional predicate above is defined without choice. -/
noncomputable def printed (U : Theory) : Graph.Test := Classical.choose (represents U)

theorem reads (U : Theory) : Reads (functional U) (printed U).check :=
  Classical.choose_spec (represents U)

noncomputable abbrev box (U : Theory) := Blocks.B (printed U)
noncomputable abbrev consistency (U : Theory) := Blocks.Con (box U)
noncomputable abbrev goal (U : Theory) := Blocks.sit (box U)

end Blocks.Parser

