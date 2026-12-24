import Blocks.Correlate

namespace Blocks.Parser.Scope
open SIT SIT.FragBuss SIT.Semantics
variable {D : Type} {R : Ops D} {e : Scope R}
  {u v w z : Term} {a b c d : D} {f g : Query} {p q : Prop}
  {s : Term → Query} {t : D → Prop}

theorem both (h : e.BoolQ f p) (k : e.BoolQ g q) :
    e.BoolQ (written.both f g) ((model R).both p q) :=
  neg (imp h (neg k))

theorem either (h : e.BoolQ f p) (k : e.BoolQ g q) :
    e.BoolQ (written.either f g) ((model R).either p q) :=
  imp (neg h) k

theorem lt (x : e.Num u a) (y : e.Num v b) :
    e.BoolQ (written.lt u v) ((model R).lt a b) :=
  neg (le y x)

theorem tt (e : Scope R) : e.BoolQ written.tt (model R).tt := eq (zero _) (zero _)
theorem ff (e : Scope R) : e.BoolQ written.ff (model R).ff := neg (tt _)

theorem num (e : Scope R) (n : Nat) : e.Num (written.num n) ((model R).num n) := by
  induction n with
  | zero => exact zero _
  | succ n ih => exact succ ih

theorem bit (x : e.Num u a) (y : e.Num v b) :
    e.BoolQ (written.bit u v) ((model R).bit a b) :=
  eq (msp x y) (succ (add (msp x (succ y)) (msp x (succ y))))

theorem up (x : e.Num u a) (y : e.Num v b) (h : e.Branch s t) :
    e.BoolQ (written.up u v s) ((model R).up a b t) :=
  someBit x fun i => both (le (arg e i) (y.lift i)) (h i)

theorem through (x : e.Num u a) (y : e.Num v b) (h : e.Branch s t) :
    e.BoolQ (written.through u v s) ((model R).through a b t) :=
  allBits x fun i => imp (le (arg e i) (y.lift i)) (h i)

theorem before (x : e.Num u a) (y : e.Num v b) (h : e.Branch s t) :
    e.BoolQ (written.before u v s) ((model R).before a b t) :=
  allBits x fun i => imp (lt (arg e i) (y.lift i)) (h i)

theorem inside (x : e.Num u a) (y : e.Num v b) (h : e.Branch s t) :
    e.BoolQ (written.inside u v s) ((model R).inside a b t) :=
  someBit x fun i => both (lt (arg e i) (y.lift i)) (h i)

theorem window (x : e.Num u a) (y : e.Num v b) (z : e.Num w c) (h : e.Branch s t) :
    e.BoolQ (written.window u v w s) ((model R).window a b c t) :=
  before x z fun i => imp (le (y.lift i) (arg e i)) (h i)

theorem between (x : e.Num u a) (y : e.Num v b) (z : e.Num w c) (h : e.Branch s t) :
    e.BoolQ (written.between u v w s) ((model R).between a b c t) :=
  up x z fun i => both (le (y.lift i) (arg e i)) (h i)

theorem every {α : Type} (l : List α) {f : α → Query} {g : α → Prop}
    (h : ∀ a, e.BoolQ (f a) (g a)) :
    e.BoolQ (written.every l f) ((model R).every l g) := by
  induction l with
  | nil => exact tt e
  | cons a l ih => exact both (h a) ih

theorem any {α : Type} (l : List α) {f : α → Query} {g : α → Prop}
    (h : ∀ a, e.BoolQ (f a) (g a)) :
    e.BoolQ (written.any l f) ((model R).any l g) := by
  induction l with
  | nil => exact ff e
  | cons a l ih => exact either (h a) ih

theorem allOf {l r} (h : e.ListQ l r) :
    e.BoolQ (written.allOf l) ((model R).allOf r) := by
  induction l generalizing r with
  | nil => cases r with
    | nil => exact tt e
    | cons => contradiction
  | cons a l ih => cases r with
    | nil => contradiction
    | cons b r => exact both h.1 (ih h.2)

theorem oneOf {l r} (h : e.ListQ l r) :
    e.BoolQ (written.oneOf l) ((model R).oneOf r) := by
  induction l generalizing r with
  | nil => cases r with
    | nil => exact ff e
    | cons => contradiction
  | cons a l ih => cases r with
    | nil => contradiction
    | cons b r => exact either h.1 (ih h.2)

end Blocks.Parser.Scope

