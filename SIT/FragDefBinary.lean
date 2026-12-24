import SIT.FragDef

/-!
# Two free variables for modelwise first-level definitions

The local definition calculus makes its correctness assertion for all
assignments. Here we remove any syntactically extraneous variables from
a witness, by replacing them with zero outside of binding scopes. This
leaves the syntactic alternation rank unchanged.
-/
namespace SIT.FragBuss
open Semantics

abbrev Scope := Nat → Bool

def Scope.bind (s : Scope) (i : Nat) : Scope := fun j => j == i || s j

def Term.trim (s : Scope) : Term → Term
  | .var i => if s i then .var i else .zero
  | .one => .one
  | .zero => .zero
  | .succ t => .succ (trim s t)
  | .half t => .half (trim s t)
  | .len t => .len (trim s t)
  | .add t u => .add (trim s t) (trim s u)
  | .mul t u => .mul (trim s t) (trim s u)
  | .msp t u => .msp (trim s t) (trim s u)

def Term.inScope (s : Scope) : Term → Bool
  | .var i => s i
  | .one | .zero => true
  | .succ t | .half t | .len t => inScope s t
  | .add t u | .mul t u | .msp t u => inScope s t && inScope s u

theorem Term.trim_inScope (s : Scope) (t : Term) : (t.trim s).inScope s = true := by
  induction t with
  | var i => cases h : s i <;> simp [trim,inScope,h]
  | _ => simp_all [trim,inScope]

theorem Term.trim_sharp (s : Scope) (t : Term) : (t.trim s).sharp = t.sharp := by
  cases t with
  | var i => cases h : s i <;> simp [trim,sharp,h]
  | _ => rfl

theorem Term.trim_omits (s : Scope) {x : Nat} {t : Term} (h : t.omits x = true) :
    (t.trim s).omits x = true := by
  induction t with
  | var i => cases f : s i <;> simp_all [trim,omits]
  | _ => simp_all [trim,omits]

def Formula.trim (s : Scope) : Formula → Formula
  | .eq t u => .eq (t.trim s) (u.trim s)
  | .le t u => .le (t.trim s) (u.trim s)
  | .neg a => .neg (trim s a)
  | .imp a b => .imp (trim s a) (trim s b)
  | .iff a b => .iff (trim s a) (trim s b)
  | .all i a => .all i (trim (s.bind i) a)
  | .ex i a => .ex i (trim (s.bind i) a)
  | .ball i t a => .ball i (t.trim (s.bind i)) (trim (s.bind i) a)
  | .bex i t a => .bex i (t.trim (s.bind i)) (trim (s.bind i) a)

def Formula.inScope (s : Scope) : Formula → Bool
  | .eq t u | .le t u => t.inScope s && u.inScope s
  | .neg a => inScope s a
  | .imp a b | .iff a b => inScope s a && inScope s b
  | .all i a | .ex i a => inScope (s.bind i) a
  | .ball i t a | .bex i t a => t.inScope (s.bind i) && inScope (s.bind i) a

theorem Formula.trim_inScope (s : Scope) (a : Formula) : (a.trim s).inScope s = true := by
  induction a generalizing s <;> simp_all [trim,inScope,Term.trim_inScope]

theorem Formula.trim_rank (s : Scope) (a : Formula) : (a.trim s).rank = a.rank := by
  induction a generalizing s <;> simp_all [trim,rank,Term.trim_sharp]

theorem Formula.trim_bounded (s : Scope) {a : Formula} (h : a.bounded = true) :
    (a.trim s).bounded = true := by
  induction a generalizing s with
  | ball i t a ih | bex i t a ih =>
    simp only [bounded,Bool.and_eq_true] at h
    simp only [trim,bounded,Bool.and_eq_true]
    exact ⟨Term.trim_omits _ h.1,ih _ h.2⟩
  | _ => simp_all [trim,bounded]

theorem Formula.trim_test (s : Scope) {a : Formula} {i : Nat} (h : a.test i = true) :
    (a.trim s).test i = true :=
  test_iff.mpr ⟨trim_bounded s (test_iff.mp h).1, by rw [trim_rank]; exact (test_iff.mp h).2⟩

namespace Ops
variable {D : Type} (R : Ops D)

def trimmed (σ : Val D) (s : Scope) : Val D := fun i => if s i then σ i else R.zero

theorem trimmed_set (σ : Val D) (s : Scope) (i : Nat) (v : D) :
    R.trimmed (set σ i v) (s.bind i) = set (R.trimmed σ s) i v := by
  funext j
  by_cases h : j = i <;> simp [trimmed,Scope.bind,Semantics.set,h]

theorem eval_trim (σ : Val D) (s : Scope) (t : Term) :
    R.eval σ (t.trim s) = R.eval (R.trimmed σ s) t := by
  induction t with
  | var i => cases h : s i <;> simp [Term.trim,eval,trimmed,h]
  | _ => simp_all [Term.trim,eval]

theorem sat_trim (σ : Val D) (s : Scope) (a : Formula) :
    R.sat σ (a.trim s) ↔ R.sat (R.trimmed σ s) a := by
  induction a generalizing s σ <;> simp_all only [Formula.trim,sat,eval_trim,trimmed_set]

end Ops

def twoSlots : Scope := fun j => decide (j < 2)

def DefinesTwo {D : Type} (R : Ops D) (P : D → D → Prop) (a : Formula) : Prop :=
  a.inScope twoSlots = true ∧ ∀ σ, R.sat σ a ↔ P (σ 0) (σ 1)

end SIT.FragBuss

namespace SIT.FragDef
open FragBuss Semantics
variable {D : Type} {R : Ops D} {P : D → D → Prop}

def twoInputs (D : Type) : Ctx D where
  X := D × D
  next := 2
  sat σ v := σ 0 = v.1 ∧ σ 1 = v.2
  stable := by
    intro σ v h i hi d
    exact ⟨(set_other (by omega : 0 ≠ i) _ _).trans h.1,
      (set_other (by omega : 1 ≠ i) _ _).trans h.2⟩

theorem firstInput (R : Ops D) : Num R (twoInputs D) Prod.fst :=
  ⟨.var 0,by intro j hj; change 2 ≤ j at hj; simp [Term.omits,show j ≠ 0 by omega],
    fun _ _ h => h.1⟩

theorem secondInput (R : Ops D) : Num R (twoInputs D) Prod.snd :=
  ⟨.var 1,by intro j hj; change 2 ≤ j at hj; simp [Term.omits,show j ≠ 1 by omega],
    fun _ _ h => h.2⟩

theorem binary_sig (h : Sig R (twoInputs D) (fun x => P x.1 x.2)) :
    ∃ a : Formula, a.test 1 = true ∧ DefinesTwo R P a := by
  obtain ⟨a,ha,g⟩ := h
  refine ⟨a.trim twoSlots, Formula.trim_test _ ha, Formula.trim_inScope _ _, ?_⟩
  intro σ
  rw [R.sat_trim]
  exact g _ (σ 0,σ 1) ⟨rfl,rfl⟩

theorem binary_both (h : Both R (twoInputs D) (fun x => P x.1 x.2)) :
    ∃ a b : Formula, a.test 1 = true ∧ b.piTest 1 = true ∧
      DefinesTwo R P a ∧ DefinesTwo R P b := by
  obtain ⟨a,ha,ga⟩ := binary_sig (P := P) h.yes
  obtain ⟨b,hb,gb⟩ := binary_sig (P := fun u v => ¬ P u v) h.no
  refine ⟨a,b.neg,ha,hb,ga,gb.1,?_⟩
  intro σ
  simp [Ops.sat,gb.2 σ]

end SIT.FragDef
