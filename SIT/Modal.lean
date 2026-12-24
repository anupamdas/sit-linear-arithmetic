import Std

/-!
# The implicational proof of the internal second incompleteness theorem

The object theory uses only K, S and modus ponens. Its provability
operator requires two instances of necessitation, three instances of
distribution, and positive introspection for the fixed point alone.
-/

namespace SIT.Modal

variable {F : Type}

/-- The implicational part of the object theory. The first argument of
    modus ponens is the proof of the antecedent. -/
structure Basis (pr : F → Prop) (imp : F → F → F) : Prop where
  k : ∀ a b, pr (imp a (imp b a))
  s : ∀ a b c, pr (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))
  mp : ∀ {a b}, pr a → pr (imp a b) → pr b

/-- Consistency means that a proof of the designated absurdity implies absurdity. -/
def Con (imp : F → F → F) (bot : F) (box : F → F) : F := imp (box bot) bot

variable {pr : F → Prop} {imp : F → F → F}
  {a b c : F}

/-- Prefix a proved formula by any antecedent, using K. -/
theorem Basis.prefix (base : Basis pr imp) (a : F) (hb : pr b) :
    pr (imp a b) :=
  base.mp hb (base.k b a)

/-- Combine two implications with a common antecedent, using S. -/
theorem Basis.combine (base : Basis pr imp)
    (habc : pr (imp a (imp b c))) (hab : pr (imp a b)) :
    pr (imp a c) :=
  base.mp hab (base.mp habc (base.s a b c))

/-- Composition of proved implications in the object theory. -/
theorem Basis.chain (base : Basis pr imp)
    (hab : pr (imp a b)) (hbc : pr (imp b c)) : pr (imp a c) :=
  base.combine (base.prefix a hbc) hab

/-- Precomposition, internalized using S and K. In particular c can be absurdity. -/
theorem Basis.precompose (base : Basis pr imp) (hab : pr (imp a b)) (c : F) :
    pr (imp (imp b c) (imp a c)) := by
  have h : pr (imp (imp b c) (imp (imp a b) (imp a c))) :=
    base.chain (base.k (imp b c) a) (base.s a b c)
  exact base.combine h (base.prefix (imp b c) hab)

/-- Derive consistency implies the fixed point. This stage uses the boxed
    forward projection, ordinary reverse projection, two instances of
    distribution, and D3 only at G. -/
theorem consistency_implies_fixed_point (base : Basis pr imp)
    (bot : F) (box : F → F) (G : F)
    (boxedFwd : pr (box (imp G (imp (box G) bot))))
    (rev : pr (imp (imp (box G) bot) G))
    (distFwd : pr (imp (box (imp G (imp (box G) bot)))
                       (imp (box G) (box (imp (box G) bot)))))
    (distInner : pr (imp (box (imp (box G) bot))
                         (imp (box (box G)) (box bot))))
    (d3 : pr (imp (box G) (box (box G)))) :
    pr (imp (Con imp bot box) G) := by
  have h₁ : pr (imp (box G) (box (imp (box G) bot))) :=
    base.mp boxedFwd distFwd
  have h₂ : pr (imp (box G) (imp (box (box G)) (box bot))) :=
    base.chain h₁ distInner
  have h₃ : pr (imp (box G) (box bot)) := base.combine h₂ d3
  have h₄ : pr (imp (Con imp bot box) (imp (box G) bot)) := base.precompose h₃ bot
  exact base.chain h₄ rev

/-- Exact local hypotheses. Both applications of necessitation are explicit,
    including the one to the derived implication from consistency to G. -/
theorem sit_local (base : Basis pr imp) (bot : F) (box : F → F) (G : F)
    (fwd : pr (imp G (imp (box G) bot)))
    (rev : pr (imp (imp (box G) bot) G))
    (necFwd : pr (imp G (imp (box G) bot)) → pr (box (imp G (imp (box G) bot))))
    (necCon : pr (imp (Con imp bot box) G) → pr (box (imp (Con imp bot box) G)))
    (distFwd : pr (imp (box (imp G (imp (box G) bot)))
                       (imp (box G) (box (imp (box G) bot)))))
    (distInner : pr (imp (box (imp (box G) bot))
                         (imp (box (box G)) (box bot))))
    (distCon : pr (imp (box (imp (Con imp bot box) G))
                       (imp (box (Con imp bot box)) (box G))))
    (d3 : pr (imp (box G) (box (box G)))) :
    pr (imp (box (Con imp bot box)) (box bot)) := by
  have boxedFwd := necFwd fwd
  have hg := consistency_implies_fixed_point base bot box G boxedFwd rev distFwd distInner d3
  have h₁ : pr (imp (box (Con imp bot box)) (box G)) := base.mp (necCon hg) distCon
  have h₂ : pr (imp (box G) (box bot)) :=
    base.combine (base.chain (base.mp boxedFwd distFwd) distInner) d3
  exact base.chain h₁ h₂

/-- Convenient interface for a theory with the first two derivability
    conditions. The third is still required only for the fixed point. -/
theorem sit (base : Basis pr imp) (bot : F) (box : F → F) (G : F)
    (necessitate : ∀ {a}, pr a → pr (box a))
    (distribute : ∀ a b, pr (imp (box (imp a b)) (imp (box a) (box b))))
    (fwd : pr (imp G (imp (box G) bot)))
    (rev : pr (imp (imp (box G) bot) G))
    (d3 : pr (imp (box G) (box (box G)))) :
    pr (imp (box (Con imp bot box)) (box bot)) :=
  sit_local base bot box G fwd rev necessitate necessitate
    (distribute G (imp (box G) bot))
    (distribute (box G) bot)
    (distribute (Con imp bot box) G) d3

end SIT.Modal
