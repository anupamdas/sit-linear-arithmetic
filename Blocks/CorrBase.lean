import Blocks.CorrConnect

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}
  {u v w z : Term} {a b c d : D} {f g : Query} {p q : Prop}
  {s : Term → Query} {t : D → Prop}

theorem scale (k : Nat) (h : e.Num u a) :
    e.Num (written.scale k u) ((model R).scale k a) := mul (num e _) h

theorem offset (h : e.Num u a) (k : Nat) :
    e.Num (written.offset u k) ((model R).offset a k) := add h (num e _)

theorem nibble (p : e.Num u a) (i : e.Num v b) (x : e.Num w c) :
    e.BoolQ (written.nibble u v w) ((model R).nibble a b c) :=
  eq (msp p (scale 4 i)) (add x (scale 16 (msp p (scale 4 (succ i)))))

theorem token (p : e.Num u a) (i : e.Num v b) (x : Words.Tok) :
    e.BoolQ (written.token u v x) ((model R).token a b x) :=
  nibble p i (num e _)

theorem hasLength (p : e.Num u a) (i : e.Num v b) :
    e.BoolQ (written.hasLength u v) ((model R).hasLength a b) :=
  eq (len p) (succ (scale 4 i))

theorem digitRange (p : e.Num u a) :
    e.BoolQ (written.digitRange u) ((model R).digitRange a) :=
  le p (num e _)

theorem sameDigit (p : e.Num u a) (i : e.Num v b) (q : e.Num w c) (j : e.Num z d) :
    e.BoolQ (written.sameDigit u v w z) ((model R).sameDigit a b c d) :=
  eq (add (msp p (scale 4 i)) (scale 16 (msp q (scale 4 (succ j)))))
    (add (msp q (scale 4 j)) (scale 16 (msp p (scale 4 (succ i)))))

theorem read {j m} (p : e.Num u a) (x : e.Num v b) (i : e.Num w c) (k : e.Num z d)
    (r : e.Num j m) :
    e.BoolQ (written.read u v w z j) ((model R).read a b c d m) := by
  unfold Language.read
  apply both (le (len r) k)
  apply before p k
  intro h
  exact iff (bit (x.lift h) (add (i.lift h) (arg e h))) (bit (r.lift h) (arg e h))

theorem multiple (p : e.Num u a) (i : e.Num v b) (x : e.Num w c) :
    e.BoolQ (written.multiple u v w) ((model R).multiple a b c) := by
  unfold Language.multiple
  apply up p i
  intro h
  exact eq (i.lift h) (mul (arg e h) (x.lift h))

theorem ceilMultiple (p : e.Num u a) (i : e.Num v b) (q : e.Num w c) (j : e.Num z d) :
    e.BoolQ (written.ceilMultiple u v w z) ((model R).ceilMultiple a b c d) :=
  both (multiple p j q) (both (le i j) (both (lt j (add i q)) (tt e)))

theorem gridPoint (p : e.Num u a) (i : e.Num v b) (q : e.Num w c) (j : e.Num z d) :
    e.BoolQ (written.gridPoint u v w z) ((model R).gridPoint a b c d) :=
  both (multiple p j q) (both (le j i) (both (lt i (add j q)) (tt e)))

theorem boundary (p : e.Num u a) (i : e.Num v b) :
    e.BoolQ (written.boundary u v) ((model R).boundary a b) :=
  both (eq (len i) p) (eq (len (succ i)) (succ p))

theorem cantor (p : e.Num u a) (i : e.Num v b) :
    e.Num (written.cantor u v) ((model R).cantor a b) :=
  add (half (mul (add p i) (succ (add p i)))) i

theorem shorter (x : e.Num u a) (y : e.Num v b) (k : e.Num w c) :
    e.BoolQ (written.shorter u v w) ((model R).shorter a b c) :=
  either (both (le x y) (eq x k)) (both (le y x) (eq y k))

theorem occurs (j : Plain.Channel) (h : e.Num u a) :
    e.BoolQ (written.occurs j u) ((model R).occurs j a) := by
  unfold Language.occurs
  apply any
  intro i
  exact eq h (num e i)

theorem increment (j : Plain.Channel) (x : e.Num u a) (y : e.Num v b) (k : e.Num w c) :
    e.BoolQ (written.increment j u v w) ((model R).increment j a b c) :=
  both (imp (occurs j x) (eq k (succ y))) (imp (neg (occurs j x)) (eq k y))

end Blocks.Parser.Scope

