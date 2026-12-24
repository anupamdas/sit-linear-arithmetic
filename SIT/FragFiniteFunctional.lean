import SIT.FragFiniteRank
import SIT.FragCalcSound
import SIT.FragBuss
import SIT.FragModalCore

/-!
# The literal bounded replay assertion about H in the smash-free Buss hierarchy

For one standard rank, an explicit syntactically bounded Buss formula
agrees with OrdinaryH.checker at *all* assignments of *all* higher models.
For each fixed A, some standard rank suffices for the polynomial theorem
with this bounded formula and the term (p+2)^d. The object of the box
operator is always H. No tester for the host fragment is substituted.
-/
namespace SIT.FragFinite
open Semantics Form OrdinaryH Words FragBuss
open Arithmetic (base)

/-- Interpretation in the full functional model of a given level. -/
theorem transfer_to_buss {D : Type} (R : Ops D) {i : Nat} (h : R.Models i)
    {a : Fm} (d : FragCalc.Provable (FragRank.test i) base a) (σ : Val D) :
    R.sat σ (translate a) :=
  (translate_sat _ _ _).mpr (FragCalc.sound h.discrete.models h.ind.graphs d σ)

theorem functional_sit_about_H :
    ∃ k, ∀ j ≥ k, ∀ {D : Type} (R : Ops D), R.Models j → ∀ σ,
      R.sat σ (translate (SITFormula checker)) := by
  obtain ⟨k,h⟩ := sit_about_H
  exact ⟨k,fun j hj _ R hm => transfer_to_buss R hm (h j hj)⟩

namespace Parameters

/-- Variables 4,...,20 stand for constants 0,...,16 and variable 21
holds the storage limit, 256 times the twelfth power of variable 3. -/
def names : Nat → Fm
  | 0 => Form.eq 2 2
  | n+1 => conj (names n) (Numeral.num (4+n) n)

def power : Nat → Fm
  | 0 => Numeral.core 1
  | n+1 => ex 1 (conj (ex 0 (conj (power n) (atom (.mul 0 3 1)))) (Form.eq 0 1))

def cap : Fm :=
  ex 0 (conj (power 12) (ex 1 (conj (Numeral.num 1 256) (atom (.mul 1 0 21)))))

def legal : Fm := conj (names 17) cap

theorem names_wf (n : Nat) : (names n).WF := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,Numeral.wf _ _⟩

theorem power_wf (n : Nat) : (power n).WF := by
  induction n with
  | zero => exact Numeral.core_wf _
  | succ n ih => exact ⟨⟨ih,trivial⟩,trivial⟩

theorem legal_wf : legal.WF :=
  ⟨names_wf _,power_wf _,Numeral.wf _ _,trivial⟩

variable {D : Type} {M : Str D} (U : RingOps M)

theorem names_iff (σ : Val D) (n : Nat) :
    M.sat σ (names n) ↔ ∀ i < n, σ (4+i) = U.emb i := by
  induction n with
  | zero => simp [names,Form.eq,Str.sat,Str.atomic]
  | succ n ih =>
    rw [names,Str.sat_conj,ih,U.toStandard.num_iff]
    constructor
    · rintro ⟨f,h⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|rfl
      · exact f i g
      · exact h
    · intro h
      exact ⟨fun i hi => h _ (by omega),h n (by omega)⟩

theorem power_iff (σ : Val D) (n : Nat) :
    M.sat σ (power n) ↔ σ 0 = FragModal.power U (σ 3) n := by
  induction n generalizing σ with
  | zero => exact U.toStandard.core_iff σ 1
  | succ n ih =>
    simp [power,Str.sat_ex,Str.sat_conj,ih,Form.eq,Str.sat,Str.atomic,
      Semantics.set,U.mul_iff,FragModal.power]

theorem cap_iff (σ : Val D) :
    M.sat σ cap ↔ σ 21 = U.mulFn (U.emb 256) (FragModal.power U (σ 3) 12) := by
  simp [cap,Str.sat_ex,Str.sat_conj,power_iff U,U.toStandard.num_iff,
    Str.sat,Str.atomic,Semantics.set,U.mul_iff,eq_comm]

theorem power_eq (m : Param.Model) (x : m.D) (n : Nat) :
    FragModal.power m.R x n = Scan.power m x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FragModal.power,Scan.power,ih]

theorem legal_iff (m : Param.Model) (σ : Val m.D) :
    m.M.sat σ legal ↔
      (UniformB.capped UniformB.scanLimit).sat m σ (σ 2,σ 3) := by
  rw [legal,Str.sat_conj,names_iff m.R,cap_iff m.R,power_eq]
  exact ⟨fun h => ⟨⟨rfl,rfl,h.1⟩,h.2⟩, fun h => ⟨h.1.2.2,h.2⟩⟩

noncomputable def body : Fm := OrdinaryH.bounded.choose

theorem body_bounded : body.bounded = true := OrdinaryH.bounded.choose_spec.1

def assertion (t a : Fm) : Fm := imp legal (iff t a)

/-- A *single* derivation establishes the checker equivalence when its
parameters are assigned correctly. No assumption about arbitrary models of
the fragment is made until after we have this derivation. -/
theorem body_valid : Provable base (assertion checker.check body) := by
  refine Canon.complete ⟨legal_wf,checker.wf,Form.bounded_wf body_bounded⟩ ?_
  intro D nd M hb hi σ hs
  let m : Param.Model := ⟨D,M,ringOps hb,hi⟩
  exact OrdinaryH.bounded.choose_spec.2.2.2 m σ ((legal_iff m σ).mp hs)

end Parameters

namespace BussBound

def num : Nat → Term
  | 0 => .zero
  | n+1 => .succ (num n)

def powTerm (t : Term) : Nat → Term
  | 0 => .one
  | n+1 => .mul (powTerm t n) t

def limit : Term := .mul (num 256) (powTerm (.var 3) 12)

def bind (i : Nat) (t : Term) (a : Formula) : Formula :=
  .ball i t (.imp (.eq (.var i) t) a)

def constants : Nat → Formula → Formula
  | 0, a => a
  | n+1, a => constants n (bind (4+n) (num n) a)

noncomputable def proofTest : Formula :=
  constants 17 (bind 21 limit (translate Parameters.body))

noncomputable def checks (A : Fm) : Formula :=
  bind 2 (num (code A)) proofTest

def bound (d : Nat) : Term := powTerm (.add (.var 3) (num 2)) d

noncomputable def matrix (A : Fm) (d : Nat) : Formula :=
  .imp (checks A) (.bex 7 (bound d) (bind 3 (.var 7) (checks (theory.box A))))

theorem num_omits (n i : Nat) : (num n).omits i = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem limit_omits : limit.omits 21 = true := by
  simp only [limit,Term.omits,num_omits]
  decide

theorem bound_omits (d : Nat) : (bound d).omits 7 = true := by
  induction d with
  | zero => rfl
  | succ d ih => exact (Bool.and_eq_true _ _).mpr ⟨ih,rfl⟩

theorem constants_bounded (n : Nat) (a : Formula) :
    (constants n a).bounded = a.bounded := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [constants,ih,bind,Formula.bounded,num_omits]

theorem test_bounded : proofTest.bounded = true := by
  simp [proofTest,constants_bounded,bind,Formula.bounded,limit_omits,
    translate_bounded,Parameters.body_bounded]

theorem checks_bounded (A : Fm) : (checks A).bounded = true := by
  simp [checks,bind,Formula.bounded,num_omits,test_bounded]

theorem matrix_bounded (A : Fm) (d : Nat) : (matrix A d).bounded = true := by
  simp [matrix,Formula.bounded,checks_bounded,bound_omits,bind,Term.omits]

variable {D : Type} (R : Ops D) (hd : R.Discrete) (U : RingOps R.graphs)

theorem num_eval (n : Nat) (σ : Val D) : R.eval σ (num n) = U.emb n := by
  induction n with
  | zero => exact (U.zero _).mp rfl
  | succ n ih =>
    apply (U.succ n _).mp
    change R.succ (U.emb n) = R.succ (R.eval σ (num n))
    rw [ih]

include hd

theorem pow_eval (t : Term) (n : Nat) (σ : Val D) :
    R.eval σ (powTerm t n) = FragModal.power U (R.eval σ t) n := by
  induction n with
  | zero => exact hd.succ_zero.symm.trans (num_eval R U 1 σ)
  | succ n ih =>
    rw [powTerm,Ops.eval,ih,UniformB.Inline.mul R.toOps U]
    rfl

theorem eval_bound (σ : Val D) (d : Nat) :
    R.eval σ (bound d) = FragModal.power U (U.addFn (σ 3) (U.emb 2)) d := by
  have add (a b : D) : R.add a b = U.addFn a b := ((U.add_iff a b _).mp rfl).symm
  rw [bound,pow_eval R hd U,Ops.eval,Ops.eval,num_eval R U,add]

theorem bind_sat (σ : Val D) (i : Nat) (t : Term) (ht : t.omits i = true) (a : Formula) :
    R.sat σ (bind i t a) ↔ R.sat (set σ i (R.eval σ t)) a := by
  simp only [bind,Ops.sat,Ops.eval,R.eval_set _ _ _ _ ht,set_self]
  exact ⟨fun h => h _ (hd.refl _) rfl,by rintro h _ _ rfl; exact h⟩

theorem constants_iff (σ : Val D) (n : Nat) (a : Formula) (P : Prop)
    (h : ∀ τ : Val D, τ 2 = σ 2 → τ 3 = σ 3 → (∀ i < n, τ (4+i) = U.emb i) →
      (R.sat τ a ↔ P)) : R.sat σ (constants n a) ↔ P := by
  induction n generalizing a with
  | zero => exact h σ rfl rfl (by simp)
  | succ n ih =>
    rw [constants]
    apply ih
    intro τ h2 h3 hτ
    rw [bind_sat R hd _ _ _ (num_omits _ _),num_eval R U]
    apply h
    · rw [set_other (by omega : 2 ≠ 4+n),h2]
    · rw [set_other (by omega : 3 ≠ 4+n),h3]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · rw [set_other (by omega : 4+i ≠ 4+n),hτ i hlt]
      · exact set_self ..

theorem test_iff (hv : R.graphs.Valid
    (Parameters.assertion checker.check Parameters.body)) (σ : Val D) :
    R.sat σ proofTest ↔ FragModal.TestAt checker R.graphs (σ 3) (σ 2) := by
  letI : Nonempty D := ⟨R.zero⟩
  let V := ringOps hd.models
  apply constants_iff R hd V
  intro τ h₂ h₃ hτ
  rw [bind_sat R hd _ _ _ limit_omits,translate_sat]
  let ρ := set τ 21 (R.eval τ limit)
  have e2 : ρ 2 = σ 2 := by simp [ρ,h₂]
  have e3 : ρ 3 = σ 3 := by simp [ρ,h₃]
  have hc : R.graphs.sat ρ Parameters.legal := by
    rw [Parameters.legal,Str.sat_conj,Parameters.names_iff V,Parameters.cap_iff V]
    refine ⟨fun i hi => (set_other (by omega : 4+i ≠ 21) _ _).trans (hτ i hi),?_⟩
    change R.eval τ limit = V.mulFn (V.emb 256) (FragModal.power V (τ 3) 12)
    rw [limit,Ops.eval,UniformB.Inline.mul R.toOps V,num_eval R V,pow_eval R hd V]
    rfl
  refine (show R.graphs.sat ρ checker.check ↔ R.graphs.sat ρ Parameters.body
    from hv ρ hc).symm.trans ?_
  rw [FragModal.sat_test,e2,e3]

theorem checks_iff (hv : R.graphs.Valid
    (Parameters.assertion checker.check Parameters.body)) (A : Fm) (σ : Val D) :
    R.sat σ (checks A) ↔ FragModal.Certified U.toStandard checker (σ 3) A := by
  rw [checks,bind_sat R hd _ _ _ (num_omits _ _),num_eval R U,test_iff R hd hv,
    set_self,set_other (by decide : 3 ≠ 2)]
  rfl

theorem sat_all (hv : R.graphs.Valid
    (Parameters.assertion checker.check Parameters.body)) (A : Fm) (d : Nat) (σ : Val D) :
    R.sat σ (.all 3 (matrix A d)) ↔
      R.graphs.sat σ (UniformB.replaySentence checker A d) := by
  letI : Nonempty D := ⟨R.zero⟩
  let V := ringOps hd.models
  rw [FragModal.sat_replay checker V]
  simp only [matrix,Ops.sat,bind_sat R hd _ 3 (.var 7) (by decide),Ops.eval,
    checks_iff R hd V hv,eval_bound R hd V,set_self,set_other (by decide : 7 ≠ 3),
    FragModal.BoundedReplay]
  rfl

omit hd in
theorem bounded_checker :
    ∃ k, ∀ j ≥ k, ∀ {E : Type} (B : Ops E), B.Models j → ∀ σ,
      (B.sat σ proofTest ↔ B.sat σ (translate checker.check)) := by
  obtain ⟨k,h⟩ := provable_iff_eventual.mp Parameters.body_valid
  refine ⟨k,?_⟩
  intro j hj E B hm σ
  rw [test_iff B hm.discrete (FragCalc.sound hm.discrete.models hm.ind.graphs (h j hj)),
    translate_sat,FragModal.sat_test]

omit hd in
theorem polynomial (A : Fm) :
    ∃ d k, (matrix A d).bounded = true ∧ ∀ j ≥ k,
      ∀ {E : Type} (B : Ops E), B.Models j → ∀ σ,
        B.sat σ (.all 3 (matrix A d)) := by
  obtain ⟨k,h⟩ := provable_iff_eventual.mp Parameters.body_valid
  obtain ⟨d,l,h'⟩ := polynomial_about_H A
  refine ⟨d,max k l,matrix_bounded A d,?_⟩
  intro j hj E B hm σ
  have he := FragCalc.sound hm.discrete.models hm.ind.graphs (h j (by omega))
  exact (sat_all B hm.discrete he _ _ σ).mpr
    (FragCalc.sound hm.discrete.models hm.ind.graphs (h' j (by omega)) σ)

end BussBound
end SIT.FragFinite
