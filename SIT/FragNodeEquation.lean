import SIT.FragNodeLayout

/-!
# Constructor equations for axiom premises

Each equation expresses the elimination direction of a literal
constructor graph. Its arguments name predicate letters.
-/
namespace SIT.FragNodeEquation
open Form Words
variable {P : Type}

noncomputable def raw1 (d : Tok) (j : P) :=
  ex 2 (conj (FragNode.ctor1 d).body.embed (hole j 2))

noncomputable def raw2 (d : Tok) (j k : P) :=
  ex 2 (ex 3 (conj (FragNode.ctor d).body.embed (conj (hole j 2) (hole k 3))))

noncomputable def raw3 (d : Tok) (j k l : P) :=
  ex 2 (ex 3 (ex 4 (conj (FragNode.ctor3 d).body.embed
    (conj (hole j 2) (conj (hole k 3) (hole l 4))))))

noncomputable def eq1 (d : Tok) (i j : P) := all 0 (imp (hole i 0) (raw1 d j))
noncomputable def eq2 (d : Tok) (i j k : P) := all 0 (imp (hole i 0) (raw2 d j k))
noncomputable def eq3 (d : Tok) (i j k l : P) := all 0 (imp (hole i 0) (raw3 d j k l))

end SIT.FragNodeEquation
