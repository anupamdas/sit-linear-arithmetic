import Blocks.States

/-!
# The same query tree for both induction rules

The branch for the polynomial step uses the printed half diagram,
including its actual reserved variables. All ordinary logical branches
are imported from ModelSchema. Every choice in a pattern is made among
intervals of this one candidate line.
-/

namespace Blocks.Parser
open SIT SIT.Words SIT.ModelSchema SIT.ModelSchema.Expr

def polynomial (a : ModelSchema.Expr) :=
  let x := lit (varWord 0)
  let y := lit (varWord 1)
  impC (conjC (allC x (impC (zeroC x) a))
    (allC y (impC (allC x (impC (lit (word halfTest)) a))
      (allC x (impC (eqC x y) a))))) (allC x a)

def inductionCase : Theory → ModelSchema.Query
  | .pind => .bind .matrix (.matchWord (polynomial (.arg 0)))
  | .ind _ => indCase

def queries (U : Theory) : ModelSchema.Query :=
  let more := ModelSchema.Query.either eqReflCase
    (.either eqSymmCase (.either eqTransCase (.either denCase
      (.either ax12Case (.either bdCase (inductionCase U))))))
  .either propositional (.either quantifier (.either more
    (.either congruence (.either vacuity .basic))))

theorem queries_ind (i : Nat) : queries (.ind i) = axioms := rfl

namespace Region
variable {L : Language} (r : Region L) (U : Theory)

def kind (v : Span L) : ModelSchema.Kind → L.B
  | .name => v.name r.p
  | .form => r.form v
  | .matrix => r.matrix U v

def run (u : Span L) : ModelSchema.Query → (Nat → Span L) → L.B
  | .bind k q, ρ => u.part r.p fun v => L.both (r.kind U v k) (run u q (extend ρ v))
  | .either p q, ρ => L.either (run u p ρ) (run u q ρ)
  | .both p q, ρ => L.both (run u p ρ) (run u q ρ)
  | .different i j, ρ => L.neg ((ρ i).same r.p (ρ j))
  | .matchWord e, ρ => u.expr r.p ρ e
  | .basic, _ => L.any Blocks.base (fun a => u.literal r.p (word a))

def isAxiom (u : Span L) := r.run U u (queries U) (fun _ => ⟨u.start,u.start⟩)

end Region
end Blocks.Parser

