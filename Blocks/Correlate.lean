import Blocks.Formula

/-!
# Relating the two readings of a program

All free arguments have their values under the current assignment.
A quantifier uses the next fresh index and extends that assignment.
The arithmetic structure here does not have to satisfy even Basic.
-/
namespace Blocks.Parser
open SIT SIT.FragBuss SIT.Semantics

structure Scope {D : Type} (R : Ops D) where
  n : Nat
  σ : Val D

namespace Scope
variable {D : Type} {R : Ops D} (e : Scope R)

def enter (v : D) : Scope R := ⟨e.n+1,set e.σ e.n v⟩

structure Num (t : Term) (v : D) : Prop where
  fresh : ∀ j, e.n ≤ j → t.omits j = true
  eval : R.eval e.σ t = v

def BoolQ (p : Query) (b : Prop) :=
  R.sat e.σ (p e.n).val ↔ b

structure Block (x : Input written) (y : Input (model R)) : Prop where
  p : e.Num x.p y.p
  a : e.Num x.a y.a
  tapes : ∀ i, e.Num (x.tapes i) (y.tapes i)

structure Area (x : Region written) (y : Region (model R)) : Prop where
  data : e.Block x.toInput y.toInput
  b : e.Num x.b y.b
  m : e.Num x.m y.m
  h : e.Num x.h y.h
  group : e.Num x.group y.group
  page : e.Num x.page y.page

structure Cut (x : Span written) (y : Span (model R)) : Prop where
  start : e.Num x.start y.start
  stop : e.Num x.stop y.stop

def Branch (f : Term → Query) (g : D → Prop) :=
  ∀ d, (e.enter d).BoolQ (f (.var e.n)) (g d)

def ListQ : List Query → List Prop → Prop
  | [],[] => True
  | p::ps,b::bs => e.BoolQ p b ∧ ListQ ps bs
  | _,_ => False

variable {e} {u v : Term} {a b : D} {f g : Query} {p q : Prop}
  {s : Term → Query} {t : D → Prop}

theorem Num.lift (h : e.Num u a) (x : D) : (e.enter x).Num u a :=
  ⟨fun _ l => h.fresh _ (Nat.le_trans (Nat.le_succ _) l),
    (R.eval_set _ _ _ _ (h.fresh _ (Nat.le_refl _))).trans h.eval⟩

theorem Block.lift {x y} (h : e.Block x y) (v : D) : (e.enter v).Block x y :=
  ⟨h.p.lift _,h.a.lift _,fun i => (h.tapes i).lift _⟩

theorem Area.lift {x y} (h : e.Area x y) (v : D) : (e.enter v).Area x y :=
  ⟨h.data.lift _,h.b.lift _,h.m.lift _,h.h.lift _,h.group.lift _,h.page.lift _⟩

theorem Cut.lift {x y} (h : e.Cut x y) (v : D) : (e.enter v).Cut x y :=
  ⟨h.start.lift _,h.stop.lift _⟩

theorem arg (e : Scope R) (x : D) : (e.enter x).Num (.var e.n) x :=
  ⟨by intro j h; change e.n+1 ≤ j at h; simp [Term.omits,show j ≠ e.n by omega],
    set_self ..⟩

theorem zero (e : Scope R) : e.Num written.zero (model R).zero :=
  ⟨fun _ _ => rfl,rfl⟩
theorem one (e : Scope R) : e.Num written.one (model R).one :=
  ⟨fun _ _ => rfl,rfl⟩

theorem succ (x : e.Num u a) :
    e.Num (written.succ u) ((model R).succ a) :=
  ⟨x.fresh,congrArg R.succ x.eval⟩

theorem half (x : e.Num u a) :
    e.Num (written.half u) ((model R).half a) :=
  ⟨x.fresh,congrArg R.half x.eval⟩

theorem len (x : e.Num u a) :
    e.Num (written.len u) ((model R).len a) :=
  ⟨x.fresh,congrArg R.len x.eval⟩

theorem add (x : e.Num u a) (y : e.Num v b) :
    e.Num (written.add u v) ((model R).add a b) :=
  ⟨fun j h => Bool.and_eq_true_iff.mpr ⟨x.fresh j h,y.fresh j h⟩,congr (congrArg R.add x.eval) y.eval⟩

theorem mul (x : e.Num u a) (y : e.Num v b) :
    e.Num (written.mul u v) ((model R).mul a b) :=
  ⟨fun j h => Bool.and_eq_true_iff.mpr ⟨x.fresh j h,y.fresh j h⟩,congr (congrArg R.mul x.eval) y.eval⟩

theorem msp (x : e.Num u a) (y : e.Num v b) :
    e.Num (written.msp u v) ((model R).msp a b) :=
  ⟨fun j h => Bool.and_eq_true_iff.mpr ⟨x.fresh j h,y.fresh j h⟩,congr (congrArg R.msp x.eval) y.eval⟩

theorem eq (x : e.Num u a) (y : e.Num v b) :
    e.BoolQ (written.eq u v) ((model R).eq a b) := by
  change R.eval e.σ u = R.eval e.σ v ↔ a = b
  rw [x.eval,y.eval]

theorem le (x : e.Num u a) (y : e.Num v b) :
    e.BoolQ (written.le u v) ((model R).le a b) := by
  change R.le (R.eval e.σ u) (R.eval e.σ v) ↔ R.le a b
  rw [x.eval,y.eval]

theorem neg (h : e.BoolQ f p) :
    e.BoolQ (written.neg f) ((model R).neg p) := not_congr h

theorem imp (h : e.BoolQ f p) (k : e.BoolQ g q) :
    e.BoolQ (written.imp f g) ((model R).imp p q) := imp_congr h k

theorem iff (h : e.BoolQ f p) (k : e.BoolQ g q) :
    e.BoolQ (written.iff f g) ((model R).iff p q) := iff_congr h k

theorem someBit (x : e.Num u a) (h : e.Branch s t) :
    e.BoolQ (written.someBit u s) ((model R).someBit a t) := by
  change R.sat e.σ (bind true u s e.n).val ↔ ∃ v, R.le v (R.len a) ∧ t v
  simp only [bind,x.fresh e.n (Nat.le_refl _),dif_pos,if_true,Ops.sat,Ops.eval]
  apply exists_congr; intro v
  rw [R.eval_set _ _ _ _ (x.fresh e.n (Nat.le_refl _)),x.eval]
  exact and_congr Iff.rfl (h v)

theorem allBits (x : e.Num u a) (h : e.Branch s t) :
    e.BoolQ (written.allBits u s) ((model R).allBits a t) := by
  change R.sat e.σ (bind false u s e.n).val ↔ ∀ v, R.le v (R.len a) → t v
  simp only [bind,x.fresh e.n (Nat.le_refl _),dif_pos,Bool.false_eq_true,if_false,Ops.sat,Ops.eval]
  apply forall_congr'; intro v
  rw [R.eval_set _ _ _ _ (x.fresh e.n (Nat.le_refl _)),x.eval]
  exact imp_congr Iff.rfl (h v)

end Scope
end Blocks.Parser

