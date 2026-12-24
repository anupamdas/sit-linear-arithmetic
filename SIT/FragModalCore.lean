import SIT.Fixed
import SIT.UniformPolynomial

/-!
# Fixed-point semantics without bounded induction

The numerical prefix calculation is the same one used in the original
calculus. Its certificate proof works on the standard initial segment of
any model of the finite base, independently of the induction schema.
The witness and target of a Hilbert proof test may both be nonstandard.
-/
namespace SIT.FragModal
open Semantics Form Words Graph Fixed

variable {D : Type} {M : Str D}

/-- Only values of variables 2 and 3 are relevant to a proof test. -/
def TestAt (t : Test) (M : Str D) (p a : D) : Prop :=
  ∃ σ : Val D, σ 2 = a ∧ σ 3 = p ∧ M.sat σ t.check

theorem sat_test (t : Test) (M : Str D) (σ : Val D) :
    M.sat σ t.check ↔ TestAt t M (σ 3) (σ 2) := by
  refine ⟨fun h => ⟨σ,rfl,rfl,h⟩,?_⟩
  rintro ⟨τ,ha,hp,ht⟩
  refine (M.sat_free t.check ?_).mp ht
  intro i hi
  by_cases h₂ : i = 2
  · exact h₂ ▸ ha
  by_cases h₃ : i = 3
  · exact h₃ ▸ hp
  exact (hi (t.fresh i h₂ h₃)).elim

variable (s : Standard M) (t : Test)

def Certified (s : Standard M) (t : Test) (p : D) (A : Fm) :=
  TestAt t M p (s.emb (code A))

def HasProof (s : Standard M) (t : Test) (A : Fm) :=
  ∃ p, Certified s t p A

theorem sat_prf (A : Fm) (σ : Val D) :
    M.sat σ (UniformB.prf t A) ↔ Certified s t (σ 3) A := by
  simp only [UniformB.prf, Str.sat, s.num_iff, set_self, sat_test t M,
    set_other (by decide : 3 ≠ 2)]
  exact ⟨fun h => h _ rfl, fun h _ e => e.symm ▸ h⟩

theorem sat_box (A : Fm) (σ : Val D) :
    M.sat σ ((withChecker t).box A) ↔ HasProof s t A := by
  change M.sat σ (all 2 (imp (Numeral.num 2 (code A)) (ex 3 t.check))) ↔ _
  simp only [Str.sat, s.num_iff, set_self, Str.sat_ex, sat_test t M,
    set_other (by decide : 2 ≠ 3)]
  exact ⟨fun h => h _ rfl, fun h _ e => e.symm ▸ h⟩

theorem sat_diag (n : Nat) (σ : Val D) (he : σ 4 = s.emb n) :
    M.sat σ (withChecker t).graph ↔
      σ 2 = s.emb ((withChecker t).diag.applyCode n) := by
  rw [Header.applyCode_eq _ rfl rfl]
  exact Least.sat_iff algorithm.spec s σ n he

theorem sat_indirect (A : Fm) (σ : Val D) (he : σ 4 = s.emb (code A)) :
    M.sat σ (withChecker t).diag.indirect ↔
      HasProof s t ((withChecker t).diag.diagonal A) := by
  let d := (withChecker t).diag
  have h (i : D) : M.sat (set σ 2 i) (withChecker t).graph ↔
      i = s.emb (code (d.diagonal A)) := by
    rw [sat_diag s t (code A) _ (by simp [he]), set_self, Diagonal.Data.applyCode_code]
    rfl
  change M.sat σ (all 2 (imp (withChecker t).graph (ex 3 t.check))) ↔ _
  simp only [Str.sat, h, Str.sat_ex, sat_test t M, set_self,
    set_other (by decide : 2 ≠ 3)]
  exact ⟨fun g => g _ rfl, fun g _ e => e.symm ▸ g⟩

theorem sat_fixed (σ : Val D) :
    M.sat σ (withChecker t).G ↔ ¬ HasProof s t (withChecker t).G := by
  let d := (withChecker t).diag
  change M.sat σ (all 4 (imp (Numeral.num 4 (code d.seed)) (imp d.indirect bot))) ↔ _
  simp only [Str.sat, s.num_iff, set_self]
  constructor
  · intro h hp
    exact h _ rfl ((sat_indirect s t d.seed _ (set_self _ _ _)).mpr hp) (fun _ => rfl)
  · intro h i hi hind
    exact (h ((sat_indirect s t d.seed _ ((set_self _ _ _).trans hi)).mp hind)).elim

include s in
theorem sat_fixed_iff (σ : Val D) :
    M.sat σ (withChecker t).G ↔
      M.sat σ (imp ((withChecker t).box (withChecker t).G) bot) := by
  rw [sat_fixed s, Str.sat, sat_box s]
  exact ⟨fun h p => (h p).elim, fun h p => h p (fun _ => rfl)⟩

/-- The relational bound evaluates in the ordered semiring itself.
    This recursion is only on the standard exponent. -/
def power (R : RingOps M) (v : D) : Nat → D
  | 0 => R.emb 1
  | n+1 => R.mulFn (power R v n) v

variable (R : RingOps M)
theorem sat_factor (σ : Val D) :
    M.sat σ Polynomial.factor ↔ σ 1 = R.addFn (σ 3) (R.emb 2) := by
  simp [Polynomial.factor, Polynomial.plusOne, Str.sat_ex, Str.sat_conj, Form.eq,
    Str.sat, Str.atomic, Semantics.set, R.succ_iff, R.add_assoc,R.add_emb,eq_comm]

theorem sat_product (σ : Val D) :
    M.sat σ Polynomial.product ↔ σ 2 = R.mulFn (σ 0) (R.addFn (σ 3) (R.emb 2)) := by
  simp [Polynomial.product, sat_factor R, Str.sat_ex, Str.sat_conj, Form.eq, Str.sat, Str.atomic,
    Semantics.set,R.mul_iff,eq_comm]

theorem sat_power (d : Nat) (σ : Val D) :
    M.sat σ (Polynomial.power d) ↔ σ 0 = power R (R.addFn (σ 3) (R.emb 2)) d := by
  induction d generalizing σ with
  | zero => exact R.toStandard.core_iff σ 1
  | succ d ih =>
    simp [Polynomial.power,sat_product R, Str.sat_ex, Str.sat_conj, ih, Form.eq, Str.sat,
      Str.atomic, Semantics.set,power]

theorem sat_bound (d : Nat) (σ : Val D) :
    M.sat σ (Polynomial.bound d) ↔ σ 7 = power R (R.addFn (σ 3) (R.emb 2)) d := by
  simp [Polynomial.bound,sat_power R, Str.sat_ex, Str.sat_conj, Form.eq, Str.sat, Str.atomic,
    Semantics.set]

def BoundedReplay (R : RingOps M) (t : Test) (A : Fm) (d : Nat) :=
  ∀ p, Certified R.toStandard t p A →
    ∃ q, M.le q (power R (R.addFn p (R.emb 2)) d) ∧
      Certified R.toStandard t q ((withChecker t).box A)

theorem sat_replay (A : Fm) (d : Nat) (σ : Val D) :
    M.sat σ (UniformB.replaySentence t A d) ↔ BoundedReplay R t A d := by
  simp only [UniformB.replaySentence, Str.sat, Str.sat_ex, Str.sat_conj,
    sat_prf R.toStandard t, sat_bound R,
    set_self,set_other (by decide : 3 ≠ 7),set_other (by decide : 7 ≠ 3),
    Classical.not_forall,Classical.not_imp,Classical.not_not]
  constructor
  · intro h p hp
    obtain ⟨_,rfl,q,hq,hc⟩ := h p hp
    exact ⟨q,hq,hc⟩
  · intro h p hp
    obtain ⟨q,hq,hc⟩ := h p hp
    exact ⟨_,rfl,q,hq,hc⟩

end SIT.FragModal
