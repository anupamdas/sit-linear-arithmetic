import SIT.SharpTypedDef
import SIT.SharpChecker
import SIT.SharpGrammar

/-!
# Checking functional guards on internal prefix words

Each input name is printed inside the guard. Thus existential name
choices in the syntax test are searches over substrings of the guard.
Repeated names are compared literally. Variables 1 through 4 are
reserved, in agreement with the ordinary instruction decoder.
-/
namespace SIT.Sharp.Syntax
open Uniform Words
open FragPresentation
open FragCheck.Pattern (Occurs uses)
open Matcher (expr)
open ModelSchema (Expr)
open ModelSchema.Expr
noncomputable section
variable {m : World}
namespace GuardTests

def Active (x : m.R.Word) := x.isName ∧
  x ≠ m.R.word (varWord 1) ∧ x ≠ m.R.word (varWord 2) ∧
  x ≠ m.R.word (varWord 3) ∧ x ≠ m.R.word (varWord 4)
def Arg (x a : m.R.Word) := Active a ∧ a ≠ x

def size (L : Fm) (a x : Expr) : Expr :=
  let two := lit (varWord 2)
  let three := lit (varWord 3)
  allC two (impC (eqC two a) (allC three (impC (eqC three x) (lit (word L)))))

def half : Expr :=
  let four := lit (varWord 4)
  allC four (impC (addC (arg 0) (arg 0) four)
    (impC (negC (eqC four (arg 1))) (succC four (arg 1))))

def sharp (L : Fm) : Expr :=
  let four := lit (varWord 4)
  allC four (impC (size L (arg 1) four) (leC (arg 0) four))

def shift (L : Fm) : Expr :=
  let v2 := lit (varWord 2)
  let v3 := lit (varWord 3)
  let v4 := lit (varWord 4)
  allC v3 (impC (eqC v3 (arg 2)) (allC v2 (impC (eqC v2 (arg 1))
    (allC v4 (impC (eqC v4 (arg 0)) (lit (word (MSP.matrix L))))))))

def env (x a b : m.R.Word) : Nat → m.R.Word
  | 0 => x
  | 1 => a
  | _ => b

def matchesE (x a b g : m.R.Word) (e : Expr) :=
  g = expr m (env x a b) e

def Unary (L : Fm) (x a g : m.R.Word) :=
  matchesE x a a g (eqC (arg 1) (arg 0)) ∨
  matchesE x a a g (succC (arg 1) (arg 0)) ∨
  matchesE x a a g half ∨
  matchesE x a a g (size L (arg 1) (arg 0)) ∨
  matchesE x a a g (sharp L)

def Binary (L : Fm) (x a b g : m.R.Word) :=
  matchesE x a b g (addC (arg 1) (arg 2) (arg 0)) ∨
  matchesE x a b g (mulC (arg 1) (arg 2) (arg 0)) ∨
  matchesE x a b g (shift L)

end GuardTests
open GuardTests

def Guard (L : Fm) (x g : m.R.Word) :=
  Active x ∧ (matchesE x x x g (zeroC (arg 0)) ∨
    ∃ a, Occurs m.stream a g ∧ Arg x a ∧
      (Unary L x a g ∨ ∃ b, Occurs m.stream b g ∧ Arg x b ∧ Binary L x a b g))

namespace GuardTests
variable {Γ : Ctx} {x a b g : WFn Γ}

theorem active_def (hx : WNum Γ x) : Uniform.Pred Γ (fun m y => Active (x m y)) :=
  hx.isName.and (((hx.eq (WNum.word Γ (varWord 1))).neg).and
    (((hx.eq (WNum.word Γ (varWord 2))).neg).and
      (((hx.eq (WNum.word Γ (varWord 3))).neg).and
        (hx.eq (WNum.word Γ (varWord 4))).neg)))

theorem arg_def (hx : WNum Γ x) (ha : WNum Γ a) :
    Uniform.Pred Γ (fun m y => Arg (x m y) (a m y)) :=
  (active_def ha).and (ha.eq hx).neg

theorem matches_def (hx : WNum Γ x) (ha : WNum Γ a) (hb : WNum Γ b)
    (hg : WNum Γ g) (e : Expr) :
    Uniform.Pred Γ (fun m y => matchesE (x m y) (a m y) (b m y) (g m y) e) := by
  apply hg.eq
  apply WNum.expr (ρ := fun m y => env (x m y) (a m y) (b m y))
  intro j
  match j with
  | 0 => exact hx
  | 1 => exact ha
  | _+2 => exact hb

theorem unary_def (L : Fm) (hx : WNum Γ x) (ha : WNum Γ a) (hg : WNum Γ g) :
    Uniform.Pred Γ (fun m y => Unary L (x m y) (a m y) (g m y)) := by
  have test := matches_def hx ha ha hg
  exact (test _).or ((test _).or ((test _).or ((test _).or (test _))))

theorem binary_def (L : Fm) (hx : WNum Γ x) (ha : WNum Γ a) (hb : WNum Γ b)
    (hg : WNum Γ g) : Uniform.Pred Γ (fun m y => Binary L (x m y) (a m y) (b m y) (g m y)) :=
  (matches_def hx ha hb hg _).or ((matches_def hx ha hb hg _).or (matches_def hx ha hb hg _))

end GuardTests

theorem guard_def (L : Fm) {Γ : Ctx} {x g : WFn Γ}
    (hx : WNum Γ x) (hg : WNum Γ g) :
    Uniform.Pred Γ (fun m y => Guard L (x m y) (g m y)) := by
  refine (active_def hx).and ((matches_def hx hx hx hg _).or ?_)
  apply hg.factor
  intro Δ r e a ha
  refine (arg_def (hx.lift e) ha).and ((unary_def L (hx.lift e) ha (hg.lift e)).or ?_)
  apply (hg.lift e).factor
  intro Θ s j b hb
  have k := e.comp j
  exact (arg_def (hx.lift k) hb).and (binary_def L (hx.lift k) (ha.lift j) hb (hg.lift k))

end
end SIT.Sharp.Syntax

namespace SIT.Sharp.Syntax
open Uniform Words
open FragPresentation
open FragCheck.Pattern (Occurs uses)
open Matcher (expr)
open ModelSchema (Expr)
open ModelSchema.Expr
noncomputable section
variable {m : World}
namespace GuardTests
local notation:max "V" i:max => m.R.word (varWord i)
local notation:max "F" i:max => m.R.word (word i)

theorem var_eq {a b : Nat} : V a = V b ↔ a = b := by
  constructor
  · intro h
    exact ((var_prefix a b [] []).mp (by simpa using m.R.word_inj h)).1
  · rintro rfl; rfl

theorem active_iff (x : Nat) : Active (V x) ↔ active x := by
  simp only [Active,FragWord.Word.var_name m.ind m.R,true_and,ne_eq,var_eq,active]
  omega

theorem arg_iff (x a : Nat) : Arg (V x) (V a) ↔ active a ∧ a ≠ x := by
  simp only [Arg,active_iff,ne_eq,var_eq]

theorem bounded_name {a : m.R.Word} {g : Fm}
    (h : Occurs m.stream a (F g)) (ha : a.isName) : ∃ k, a = V k := by
  have l : m.M.le a.code (F g).code := by
    obtain ⟨p,q,e⟩ := h
    rw [e]
    exact m.R.trans (FragWord.Word.left_le_cat_code m.ind a q) (FragWord.Word.right_le_cat_code m.ind _ _)
  rw [m.R.word_code] at l
  obtain ⟨n,_,hn⟩ := m.R.small _ _ l
  obtain ⟨k,rfl⟩ := (StringArithmetic.isVar_iff _).mp
    ((FragWord.Word.name_anchor m.ind hn).mp ha)
  exact ⟨k,FragWord.Word.code_inj m.ind (hn.trans (m.R.word_code _).symm)⟩

private def render (x a b : Nat) : Expr → List Tok
  | .arg 0 => varWord x
  | .arg 1 => varWord a
  | .arg _ => varWord b
  | .lit ts => ts
  | .tag d u => d :: render x a b u
  | .cat u v => render x a b u ++ render x a b v

private theorem print_expr (x a b : Nat) (e : Expr) :
    expr m (env (V x) (V a) (V b)) e =
      m.R.word (render x a b e) := by
  induction e with
  | arg i => match i with | 0 | 1 | _+2 => rfl
  | lit => rfl
  | tag d u ih =>
    rw [expr,ih]
    exact (FragWord.word_append m.R m.ind [d] _).symm
  | cat u v h k =>
    rw [expr,h,k]
    exact (FragWord.word_append m.R m.ind _ _).symm

private theorem printed_iff (x a b : Nat) (g : Fm) (e : Expr) (g' : Fm)
    (h : render x a b e = word g') :
    matchesE (V x) (V a) (V b) (F g) e ↔ g = g' := by
  rw [matchesE,print_expr,h]
  exact ⟨fun p => word_inj (m.R.word_inj p),fun p => by rw [p]⟩

theorem zero_iff (L g : Fm) (x : Nat) :
    matchesE (V x) (V x) (V x) (F g) (zeroC (arg 0)) ↔ g = Instr.zero.guard L x :=
  printed_iff _ _ _ _ _ _ rfl

theorem unary_iff (L g : Fm) (x a : Nat) :
    Unary L (V x) (V a) (F g) ↔
      g = (Instr.copy a).guard L x ∨ g = (Instr.succ a).guard L x ∨
      g = (Instr.half a).guard L x ∨ g = (Instr.len a).guard L x ∨
      g = (Instr.sharp a).guard L x := by
  unfold Unary
  exact or_congr (printed_iff _ _ _ _ _ _ rfl) (or_congr (printed_iff _ _ _ _ _ _ rfl)
    (or_congr (printed_iff _ _ _ _ _ _ rfl) (or_congr (printed_iff _ _ _ _ _ _ rfl)
      (printed_iff _ _ _ _ _ _ rfl))))

theorem binary_iff (L g : Fm) (x a b : Nat) :
    Binary L (V x) (V a) (V b) (F g) ↔
      g = (Instr.add a b).guard L x ∨ g = (Instr.mul a b).guard L x ∨ g = (Instr.msp a b).guard L x :=
  or_congr (printed_iff _ _ _ _ _ _ rfl)
    (or_congr (printed_iff _ _ _ _ _ _ rfl) (printed_iff _ _ _ _ _ _ rfl))

private theorem part_expr (m : World) (ρ : Nat → m.R.Word) (i : Nat) (e : Expr)
    (h : uses i e = true) : Occurs m.stream (ρ i) (expr m ρ e) := by
  induction e with
  | arg j =>
    obtain rfl := beq_iff_eq.mp (show (i == j) = true from h)
    exact .self _ _
  | lit ts => contradiction
  | tag d e ih => exact (ih h).right (m.R.word [d])
  | cat e f ie jf =>
    rw [uses,Bool.or_eq_true] at h
    rcases h with he|hf
    · exact (ie he).left (expr m ρ f)
    · exact (jf hf).right (expr m ρ e)

theorem matches_occurs {x a b g : m.R.Word} {e : Expr} (h : matchesE x a b g e)
    (i : Nat) (p : uses i e = true) : Occurs m.stream (env x a b i) g := by
  unfold matchesE at h
  rw [h]
  exact part_expr m _ _ _ p

theorem unary_occurs {L : Fm} {x a g : m.R.Word} (h : Unary L x a g) :
    Occurs m.stream a g := by
  rcases h with h|h|h|h|h <;> exact matches_occurs h 1 rfl

theorem binary_occurs {L : Fm} {x a b g : m.R.Word} (h : Binary L x a b g) :
    Occurs m.stream a g ∧ Occurs m.stream b g := by
  rcases h with h|h|h <;> exact ⟨matches_occurs h 1 rfl,matches_occurs h 2 rfl⟩

end GuardTests

open GuardTests

theorem guard_standard (m : World) (L : Fm) (x : Nat) (g : Fm) :
    Guard L (m.R.word (varWord x)) (m.R.word (word g)) ↔
      (Instr.read L x g).isSome = true := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨hx,h|⟨a,oc,ha,hu|⟨b,ob,hb,h⟩⟩⟩
    · exact ⟨.zero,Instr.read_iff.mpr
        ⟨⟨(active_iff _).mp hx,by simp [Instr.inputs]⟩,(zero_iff L g x).mp h⟩⟩
    · obtain ⟨j,rfl⟩ := bounded_name oc ha.1.1
      have h1 := (active_iff _).mp hx
      have h2 := (arg_iff _ _).mp ha
      rcases (unary_iff ..).mp hu with h|h|h|h|h
      · exact ⟨.copy j,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
      · exact ⟨.succ j,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
      · exact ⟨.half j,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
      · exact ⟨.len j,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
      · exact ⟨.sharp j,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
    · obtain ⟨j,rfl⟩ := bounded_name oc ha.1.1
      obtain ⟨k,rfl⟩ := bounded_name ob hb.1.1
      have h1 := (active_iff _).mp hx
      have h2 := And.intro ((arg_iff _ _).mp ha) ((arg_iff _ _).mp hb)
      rcases (binary_iff L ..).mp h with h|h|h
      · exact ⟨.add j k,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
      · exact ⟨.mul j k,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
      · exact ⟨.msp j k,Instr.read_iff.mpr ⟨⟨h1,by simpa [Instr.inputs] using h2⟩,h⟩⟩
  · rintro ⟨o,eo⟩
    obtain ⟨⟨ok,inputs⟩,eq⟩ := Instr.read_iff.mp eo
    refine ⟨(active_iff _).mpr ok,?_⟩
    have unary (a : Nat) (ha : a ∈ o.inputs)
        (u : Unary L (m.R.word (varWord x)) (m.R.word (varWord a)) (m.R.word (word g))) :
        ∃ a, Occurs m.stream a (m.R.word (word g)) ∧ Arg (m.R.word (varWord x)) a ∧
          Unary L (m.R.word (varWord x)) a (m.R.word (word g)) :=
      ⟨_,unary_occurs u,(arg_iff _ _).mpr (inputs _ ha),u⟩
    cases o with
    | zero => exact Or.inl ((zero_iff L g x).mpr eq)
    | copy a | succ a | half a | len a | sharp a =>
      obtain ⟨v,occ,arg,h⟩ := unary a (by simp [Instr.inputs])
        ((unary_iff L g x a).mpr (by simp [eq]))
      exact Or.inr ⟨v,occ,arg,Or.inl h⟩
    | add a b | mul a b | msp a b =>
      have h := (binary_iff (m := m) L g x a b).mpr (by simp [eq])
      exact Or.inr ⟨_,(binary_occurs h).1,(arg_iff _ _).mpr (inputs _ (by simp [Instr.inputs])),
        Or.inr ⟨_,(binary_occurs h).2,(arg_iff _ _).mpr (inputs _ (by simp [Instr.inputs])),h⟩⟩

end
end SIT.Sharp.Syntax
