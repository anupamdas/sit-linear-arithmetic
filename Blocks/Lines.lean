import Blocks.Schemes

/-!
# Printed proof lines and their two inference rules

A public premise ends at a marked separator. A private premise starts
in the current block. A name in a generalization is a literal unary
name. Implication elimination compares two actual printed premises.
-/

namespace Blocks.Parser
open SIT SIT.Words
variable {L : Language}

namespace Input
variable (x : Input L)

def beginning (i : L.N) :=
  L.either (L.eq i L.zero)
    (L.inside x.p i fun j => L.both (L.eq (L.succ j) i) (L.token x.p j .sep))

/-- The upper endpoint of the span is the position of its separator. -/
def line (u : Span L) :=
  L.allOf [u.nonempty,x.beginning u.start,L.token x.p u.stop .sep,
    L.window x.p u.start u.stop (fun i => L.neg (L.token x.p i .sep))]

def marks (i : L.N) := L.bit x.mask i

end Input

namespace Region
variable (r : Region L)

def earlier (i : L.N) (f : Span L → L.B) :=
  L.inside r.p i fun t =>
  L.inside r.p t fun s =>
    L.allOf [r.line ⟨s,t⟩,L.either (L.le r.b s) (r.marks t),f ⟨s,t⟩]

def mp (u : Span L) :=
  r.earlier u.start fun a =>
  r.earlier u.start fun m =>
    L.both (m.first r.p .imp)
      (m.tail.split r.p fun b c => L.both (b.same r.p a) (c.same r.p u))

def gen (u : Span L) :=
  L.both (u.first r.p .all)
    (u.tail.split r.p fun x b =>
      L.both (x.name r.p) (r.earlier u.start (b.same r.p)))

def numbered (u : Span L) (j : L.N) :=
  L.allOf [r.line u,r.count .line (L.succ u.stop) j,
    r.count .line u.start (L.succ j)]

variable (U : Theory)

def checked (u : Span L) :=
  L.allOf [r.parsed U u, r.blank U u.stop,
    L.oneOf [r.isAxiom U u,r.gen u,r.mp u]]

def atNumber (j : L.N) :=
  L.between r.p r.b r.top fun s =>
  L.inside r.p r.top fun t =>
    L.both (r.numbered ⟨s,t⟩ j) (r.checked U ⟨s,t⟩)

def lines :=
  L.up r.p r.m fun n =>
    L.allOf [L.lt L.zero n,r.count .line r.b n,L.before r.p n (r.atNumber U)]

def ok :=
  L.allOf [r.shape,L.every channels r.counters,r.lines U]

end Region
end Blocks.Parser

