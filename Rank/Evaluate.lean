import Rank.Scanning
import Rank.Calc

/-!
# Reading an instruction of the checker inside a model
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {x y z : m.X}


abbrev lang (m : Engine) : Language where
  N := m.X
  B := Prop
  zero := 0
  one := 1
  succ x := x+1
  add := (· + ·)
  mul := (· * ·)
  len := m.R.len
  half := m.R.half
  msp := m.R.msp
  eq := Eq
  le := (· ≤ ·)
  neg := Not
  imp p q := p → q
  iff := Iff
  someBit x f := ∃ i, i ≤ m.R.len x ∧ f i
  allBits x f := ∀ i, i ≤ m.R.len x → f i

theorem lang_eq (m : Engine) : m.lang = model m.R := rfl
abbrev Pos (m : Engine) := Span m.lang
abbrev Page (m : Engine) := Region m.lang
abbrev Source (m : Engine) := Input m.lang

theorem num (m : Engine) (i : ℕ) : m.lang.num i = (i : m.X) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Language.num,ih]; rfl
theorem zero (m : Engine) : m.lang.zero = (0 : m.X) := rfl
theorem one (m : Engine) : m.lang.one = (1 : m.X) := rfl
theorem lsucc (x : m.X) : m.lang.succ x = x+1 := rfl
theorem ladd (x y : m.X) : m.lang.add x y = x+y := rfl
theorem lmul (x y : m.X) : m.lang.mul x y = x*y := rfl
theorem lhalf (x : m.X) : m.lang.half x = m.R.half x := rfl
theorem llen (x : m.X) : m.lang.len x = m.R.len x := rfl
theorem lmsp (x y : m.X) : m.lang.msp x y = m.R.msp x y := rfl
theorem leq (x y : m.X) : m.lang.eq x y ↔ x=y := Iff.rfl
theorem llt (x y : m.X) : m.lang.lt x y ↔ x<y := Iff.rfl
theorem lle (x y : m.X) : m.lang.le x y ↔ x≤y := Iff.rfl
theorem lneg (m : Engine) (p : Prop) : m.lang.neg p ↔ ¬p := Iff.rfl
theorem limp (m : Engine) (p q : Prop) : m.lang.imp p q ↔ (p → q) := Iff.rfl
theorem liff (m : Engine) (p q : Prop) : m.lang.iff p q ↔ (p ↔ q) := Iff.rfl
theorem trueL (m : Engine) : m.lang.tt ↔ True := iff_true_intro rfl
theorem falseL (m : Engine) : m.lang.ff ↔ False := iff_false_intro (fun h => h rfl)
theorem bothL (m : Engine) (p q : Prop) : m.lang.both p q ↔ p ∧ q := by
  change ¬(p → ¬q) ↔ _
  simp
theorem eitherL (m : Engine) (p q : Prop) : m.lang.either p q ↔ p ∨ q :=
  ⟨Classical.or_iff_not_imp_left.mpr,fun h => h.resolve_left⟩
theorem bitL (x y : m.X) : m.lang.bit x y ↔ Sharp.Bit m.R x y := Iff.rfl

theorem allL {A : Type} (m : Engine) (l : List A) (f : A → Prop) :
    m.lang.every l f ↔ ∀ x ∈ l, f x := by
  induction l with
  | nil => exact (trueL m).trans (by simp)
  | cons a l ih =>
    exact (bothL m (f a) (m.lang.every l f)).trans
      (by rw [ih,List.forall_mem_cons])

theorem anyL {A : Type} (m : Engine) (l : List A) (f : A → Prop) :
    m.lang.any l f ↔ ∃ x ∈ l, f x := by
  induction l with
  | nil => exact (falseL m).trans (by simp)
  | cons a l ih =>
    exact (eitherL m (f a) (m.lang.any l f)).trans
      (by simp only [ih,List.mem_cons,or_and_right,exists_or,exists_eq_left])

theorem all_nil (m : Engine) : m.lang.allOf [] ↔ True := trueL m
theorem any_nil (m : Engine) : m.lang.oneOf [] ↔ False := falseL m
theorem all_cons (m : Engine) (p : Prop) (l : List Prop) :
    m.lang.allOf (p::l) ↔ p ∧ m.lang.allOf l := bothL m p _
theorem any_cons (m : Engine) (p : Prop) (l : List Prop) :
    m.lang.oneOf (p::l) ↔ p ∨ m.lang.oneOf l := eitherL m p _

theorem someL (x : m.X) (f : m.X → Prop) :
    m.lang.someBit x f ↔ ∃ y, y ≤ m.R.len x ∧ f y := Iff.rfl
theorem everyL (x : m.X) (f : m.X → Prop) :
    m.lang.allBits x f ↔ ∀ y, y ≤ m.R.len x → f y := Iff.rfl
theorem aboveL (x y : m.X) (f : m.X → Prop) :
    m.lang.up x y f ↔ ∃ j, j ≤ m.R.len x ∧ j ≤ y ∧ f j := by
  simp only [Language.up,someL,bothL,lle]
theorem belowL (x y : m.X) (f : m.X → Prop) :
    m.lang.inside x y f ↔ ∃ j, j ≤ m.R.len x ∧ j < y ∧ f j := by
  simp only [Language.inside,someL,bothL,llt]
theorem throughL (x y : m.X) (f : m.X → Prop) :
    m.lang.through x y f ↔ ∀ j, j ≤ m.R.len x → j ≤ y → f j := Iff.rfl
theorem beforeL (x y : m.X) (f : m.X → Prop) :
    m.lang.before x y f ↔ ∀ j, j ≤ m.R.len x → j < y → f j := Iff.rfl
theorem betweenL (x y z : m.X) (f : m.X → Prop) :
    m.lang.between x y z f ↔ ∃ j, j ≤ m.R.len x ∧ j ≤ z ∧ y ≤ j ∧ f j := by
  simp only [Language.between,aboveL,bothL,lle]
theorem windowL (x y z : m.X) (f : m.X → Prop) :
    m.lang.window x y z f ↔ ∀ j, j ≤ m.R.len x → j < z → y ≤ j → f j := Iff.rfl

theorem scaleL (k : ℕ) (x : m.X) : m.lang.scale k x = (k : m.X)*x := by
  rw [Language.scale,num,lmul]
theorem offsetL (x : m.X) (k : ℕ) : m.lang.offset x k = x+(k:m.X) := by
  rw [Language.offset,num,ladd]

theorem up (h : y ≤ m.R.len x) (f : m.X → Prop) :
    m.lang.up x y f ↔ ∃ j, j ≤ y ∧ f j := by
  rw [aboveL]
  exact ⟨fun ⟨i,_,d⟩ => ⟨i,d⟩,fun ⟨i,l,d⟩ => ⟨i,l.trans h,l,d⟩⟩

theorem inside (h : y ≤ m.R.len x) (f : m.X → Prop) :
    m.lang.inside x y f ↔ ∃ j, j < y ∧ f j := by
  rw [belowL]
  exact ⟨fun ⟨i,_,d⟩ => ⟨i,d⟩,fun ⟨i,l,d⟩ => ⟨i,l.le.trans h,l,d⟩⟩

theorem before (h : y ≤ m.R.len x) (f : m.X → Prop) :
    m.lang.before x y f ↔ ∀ j, j < y → f j :=
  ⟨fun e j l => e j (l.le.trans h) l,fun e j _ => e j⟩

theorem through (h : y ≤ m.R.len x) (f : m.X → Prop) :
    m.lang.through x y f ↔ ∀ j, j ≤ y → f j :=
  ⟨fun e j l => e j (l.trans h) l,fun e j _ => e j⟩


macro "read_terms" : tactic => `(tactic| simp only [zero,one,num,lsucc,ladd,lmul,lhalf,llen,lmsp,leq,llt,lle,lneg,limp,liff,trueL,falseL,
    bothL,eitherL,bitL,allL,anyL,all_cons,all_nil,any_cons,any_nil,offsetL,scaleL,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,and_true,true_and,or_false,false_or])
macro "read_terms" " [" hs:term,* "]" : tactic => `(tactic|
  simp only [zero,one,num,lsucc,ladd,lmul,lhalf,llen,lmsp,leq,llt,lle,lneg,limp,liff,trueL,falseL,
    bothL,eitherL,bitL,allL,anyL,all_cons,all_nil,any_cons,any_nil,offsetL,scaleL,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,and_true,true_and,or_false,false_or,$[$hs:term],*])

macro "read_all" : tactic => `(tactic|
  simp only [zero,one,num,lsucc,ladd,lmul,lhalf,llen,lmsp,leq,llt,lle,lneg,limp,liff,trueL,falseL,
    bothL,eitherL,bitL,allL,anyL,all_cons,all_nil,any_cons,any_nil,offsetL,scaleL,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,and_true,true_and,or_false,false_or,someL,everyL,aboveL,belowL,beforeL,throughL,betweenL,windowL])
macro "read_all" " [" hs:term,* "]" : tactic => `(tactic|
  simp only [zero,one,num,lsucc,ladd,lmul,lhalf,llen,lmsp,leq,llt,lle,lneg,limp,liff,trueL,falseL,
    bothL,eitherL,bitL,allL,anyL,all_cons,all_nil,any_cons,any_nil,offsetL,scaleL,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,and_true,true_and,or_false,false_or,someL,everyL,aboveL,belowL,beforeL,throughL,betweenL,windowL,$[$hs:term],*])

end
end Rank.Engine

