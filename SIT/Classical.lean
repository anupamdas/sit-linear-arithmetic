import SIT.Hilbert

/-!
The classical principles used in the prefix argument follow from K, S
and the single classical axiom (¬A → ¬B) → (B → A). Every proof below
composes theorems by modus ponens. No local hypothesis or deduction
rule is added to the Hilbert calculus.
-/

namespace SIT

variable {b : List Fm} {P : Type} {A B C : Form P}

namespace HProp

/-- The same combinators can be used with ordinary provability or
    with a statement bounding the size of a family of derivations. -/
structure Core (pr : Form P → Prop) : Prop where
  k (A B : Form P) : pr (A.imp (B.imp A))
  s (A B C : Form P) : pr ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  mp {A B : Form P} : pr (A.imp B) → pr A → pr B
  cl (A B : Form P) : pr ((A.neg.imp B.neg).imp (B.imp A))

namespace Core

variable {pr : Form P → Prop} (d : Core pr)
include d

theorem identity (A : Form P) : pr (A.imp A) :=
  d.mp (d.mp (d.s A (A.imp A) A) (d.k A (A.imp A))) (d.k A A)

theorem weaken (p : pr A) (B : Form P) : pr (B.imp A) :=
  d.mp (d.k A B) p

theorem under (p : pr (A.imp (B.imp C))) (q : pr (A.imp B)) : pr (A.imp C) :=
  d.mp (d.mp (d.s A B C) p) q

theorem chain (p : pr (A.imp B)) (q : pr (B.imp C)) : pr (A.imp C) :=
  d.under (d.weaken q A) p

theorem swap (p : pr (A.imp (B.imp C))) : pr (B.imp (A.imp C)) :=
  d.chain (d.k B A) (d.mp (d.s A B C) p)

theorem pre (p : pr (A.imp B)) (C : Form P) : pr ((B.imp C).imp (A.imp C)) :=
  d.under (d.chain (d.k (B.imp C) A) (d.s A B C)) (d.weaken p _)

theorem post (p : pr (B.imp C)) (A : Form P) : pr ((A.imp B).imp (A.imp C)) :=
  d.mp (d.s A B C) (d.weaken p A)

theorem composition (A B C : Form P) : pr ((A.imp B).imp ((B.imp C).imp (A.imp C))) :=
  d.swap (d.chain (d.k (B.imp C) A) (d.s A B C))

/-- From ¬A and A one can infer B. -/
theorem absurd (A B : Form P) : pr (A.neg.imp (A.imp B)) :=
  d.chain (d.k A.neg B.neg) (d.cl B A)

theorem doubleNegElim (A : Form P) : pr (A.neg.neg.imp A) :=
  d.under (d.chain (d.absurd A.neg A.neg.neg.neg) (d.cl A A.neg.neg))
    (d.identity A.neg.neg)

theorem doubleNegIntro (A : Form P) : pr (A.imp A.neg.neg) :=
  d.mp (d.cl A.neg.neg A) (d.doubleNegElim A.neg)

/-- Contraposition. -/
theorem cp (A B : Form P) : pr ((A.imp B).imp (B.neg.imp A.neg)) :=
  d.chain (d.chain (d.pre (d.doubleNegElim A) B)
    (d.post (d.doubleNegIntro B) A.neg.neg)) (d.cl A.neg B.neg)

/-- Clavius's law. The auxiliary theorem A → A acts as a truth constant. -/
theorem clavius (A : Form P) : pr ((A.neg.imp A).imp A) :=
  d.under
    (d.chain
      (d.mp (d.s A.neg A (A.imp A).neg) (d.absurd A (A.imp A).neg))
      (d.cl A (A.imp A)))
    (d.weaken (d.identity A) _)

/-- A derivation of C from A → B can split into the cases ¬A and B. -/
theorem casesImp (A B C : Form P) :
    pr ((A.neg.imp C).imp ((B.imp C).imp ((A.imp B).imp C))) := by
  have p : pr ((B.imp C).imp ((A.imp B).imp (C.neg.imp A.neg))) :=
    d.chain (d.chain (d.cp B C) (d.composition C.neg B.neg A.neg))
      (d.pre (d.cp A B) _)
  have q : pr ((A.neg.imp C).imp ((C.neg.imp A.neg).imp C)) :=
    d.chain (d.swap (d.composition C.neg A.neg C))
      (d.post (d.clavius C) _)
  exact d.chain
    (d.chain q (d.swap (d.composition (A.imp B) (C.neg.imp A.neg) C)))
    (d.pre p _)

end Core

theorem hilbert (b : List Fm) (P : Type) : Core (@Provable P b) where
  k A B := .ax (.k A B)
  s A B C := .ax (.s A B C)
  mp := Provable.mp
  cl A B := .ax (.cl A B)

end HProp

namespace Provable

theorem absurd (A B : Form P) : Provable b (A.neg.imp (A.imp B)) :=
  (HProp.hilbert b P).absurd A B

theorem cp (A B : Form P) : Provable b ((A.imp B).imp (B.neg.imp A.neg)) :=
  (HProp.hilbert b P).cp A B

theorem casesImp (A B C : Form P) :
    Provable b ((A.neg.imp C).imp ((B.imp C).imp ((A.imp B).imp C))) :=
  (HProp.hilbert b P).casesImp A B C

end Provable
end SIT
