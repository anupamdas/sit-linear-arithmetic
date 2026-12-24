import Blocks.Spans

/-!
# Term-evaluation guards and sharp bounds

The templates used here for all the non-atomic guards are literally
the Expr values of the original SharpGuardWord development. New
variables are chosen by searching intervals in the guard.
-/

namespace Blocks.Parser
open SIT SIT.Words SIT.ModelSchema SIT.ModelSchema.Expr SIT.FragLengthGraph

def guards1 : List ModelSchema.Expr :=
  [eqC (arg 1) (arg 0),succC (arg 1) (arg 0),
   SIT.Sharp.Syntax.GuardTests.half,
   SIT.Sharp.Syntax.GuardTests.size lengthF (arg 1) (arg 0),
   SIT.Sharp.Syntax.GuardTests.sharp lengthF]

def guards2 : List ModelSchema.Expr :=
  [addC (arg 1) (arg 2) (arg 0),mulC (arg 1) (arg 2) (arg 0),
   SIT.Sharp.Syntax.GuardTests.shift lengthF]

namespace Span
variable {L : Language}

def active (u : Span L) (p : L.N) :=
  L.both (u.name p)
    (L.either (u.size L.one) (L.le (L.offset u.start 6) u.stop))

def inputName (u : Span L) (p : L.N) (x : Span L) :=
  L.both (u.active p) (L.neg (u.eqSize x))

def env (x a b : Span L) : Nat → Span L
  | 0 => x
  | 1 => a
  | _+2 => b

def guard (g : Span L) (p : L.N) (x : Span L) :=
  L.both (x.active p)
    (L.either (g.expr p (env x x x) (zeroC (arg 0)))
      (g.part p fun a =>
        L.both (a.inputName p x)
          (L.either (L.any guards1 (fun e => g.expr p (env x a a) e))
            (g.part p fun b =>
              L.both (b.inputName p x) (L.any guards2 (fun e => g.expr p (env x a b) e))))))

end Span
end Blocks.Parser

