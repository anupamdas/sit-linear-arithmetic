import Rank.Statements

/-!
# Implication, negation and biconditional transport from the Hilbert basis
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {D : Job m}

namespace Stmt
variable {A B C X Y : Stmt D}

theorem identity (A : Stmt D) : Pr (A.imp A) :=
  mp (mp (s A (A.imp A) A) (k A (A.imp A))) (k A A)

theorem weaken (p : Pr A) (B : Stmt D) : Pr (B.imp A) :=
  mp (k A B) p

theorem under (p : Pr (A.imp (B.imp C))) (q : Pr (A.imp B)) : Pr (A.imp C) :=
  mp (mp (s A B C) p) q

theorem chain (p : Pr (A.imp B)) (q : Pr (B.imp C)) : Pr (A.imp C) :=
  under (weaken q A) p

theorem swap (p : Pr (A.imp (B.imp C))) : Pr (B.imp (A.imp C)) :=
  chain (k B A) (mp (s A B C) p)

theorem pre (p : Pr (A.imp B)) (C : Stmt D) : Pr ((B.imp C).imp (A.imp C)) :=
  under (chain (k (B.imp C) A) (s A B C)) (weaken p _)

theorem post (p : Pr (B.imp C)) (A : Stmt D) : Pr ((A.imp B).imp (A.imp C)) :=
  mp (s A B C) (weaken p A)

theorem composition (A B C : Stmt D) : Pr ((A.imp B).imp ((B.imp C).imp (A.imp C))) :=
  swap (chain (k (B.imp C) A) (s A B C))

/-- From ¬A and A one can infer B. -/
theorem explode (A B : Stmt D) : Pr (A.neg.imp (A.imp B)) :=
  chain (k A.neg B.neg) (cl B A)

theorem doubleNegElim (A : Stmt D) : Pr (A.neg.neg.imp A) :=
  under (chain (explode A.neg A.neg.neg.neg) (cl A A.neg.neg))
    (identity A.neg.neg)

theorem doubleNegIntro (A : Stmt D) : Pr (A.imp A.neg.neg) :=
  mp (cl A.neg.neg A) (doubleNegElim A.neg)

/-- Contraposition. -/
theorem cp (A B : Stmt D) : Pr ((A.imp B).imp (B.neg.imp A.neg)) :=
  chain (chain (pre (doubleNegElim A) B)
    (post (doubleNegIntro B) A.neg.neg)) (cl A.neg B.neg)


theorem transport (l : Pr (X.imp A)) (r : Pr (B.imp Y)) :
    Pr ((A.imp B).imp (X.imp Y)) :=
  chain (pre l B) (post r X)

theorem iCong (l : Pr (X.imp A)) (r : Pr (B.imp Y)) (l' : Pr (A.imp X)) (r' : Pr (Y.imp B)) :
    Pr ((A.andIff B).imp (X.andIff Y)) :=
  under (chain (chain (iL A B) (transport l r)) (iI X Y))
    (chain (iR A B) (transport r' l'))

theorem detach (A : Stmt D) (h : Pr X) : Pr ((X.imp A).imp A) :=
  mp (swap (identity (X.imp A))) h

end Stmt

end
end Rank.Warp

