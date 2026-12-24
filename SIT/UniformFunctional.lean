import SIT.UniformCheck
import SIT.Functional

/-!
# Eliminating the checker parameters in functional arithmetic

Replace each numeral parameter and the storage cap by a bounded
quantifier with a term bound and an equality guard. This gives a
single functional Δ₀ checker formula with inputs 2 and 3.
-/

namespace SIT.UniformB
open Semantics Functional
open Param (Model)

namespace Inline

def num : Nat → Term
  | 0 => .zero
  | n+1 => .succ (num n)

def powTerm (x : Term) : Nat → Term
  | 0 => .one
  | n+1 => .mul (powTerm x n) x

def limitTerm : Term := .mul (num 256) (powTerm (.var 3) 12)

def bind (i : Nat) (t : Term) (a : Formula) : Formula :=
  .ball i t (.imp (.eq (.var i) t) a)

def constants : Nat → Formula → Formula
  | 0, a => a
  | n+1, a => constants n (bind (4+n) (num n) a)

def compile (a : Fm) := constants 17 (bind 21 limitTerm (translate a))

theorem num_omits (n i : Nat) : (num n).omits i = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem limit_omits : limitTerm.omits 21 = true := by
  simp only [limitTerm, Term.omits, num_omits]
  decide

theorem constants_bounded (n : Nat) (a : Formula) :
    (constants n a).bounded = a.bounded := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [constants,ih,bind,Formula.bounded,num_omits]

theorem compile_bounded (a : Fm) : (compile a).bounded = a.bounded := by
  simp [compile,constants_bounded,bind,Formula.bounded,limit_omits,translate_bounded]

variable {D : Type} (R : Ops D) (hd : R.Discrete)

theorem bind_sat (σ : Val D) (i : Nat) (t : Term) (ht : t.omits i = true) (a : Formula)
    (refl : ∀ d, R.le d d) :
    R.sat σ (bind i t a) ↔ R.sat (set σ i (R.eval σ t)) a := by
  simp only [bind,Ops.sat,Ops.eval,R.eval_set _ _ _ _ ht,set_self]
  exact ⟨fun h => h _ (refl _) rfl,by rintro h _ _ rfl; exact h⟩

variable (U : RingOps R.graphs)

theorem num_eval (n : Nat) (σ : Val D) : R.eval σ (num n) = U.emb n := by
  induction n with
  | zero => exact (U.zero _).mp rfl
  | succ n ih =>
    apply (U.succ n _).mp
    change R.succ (U.emb n) = R.succ (R.eval σ (num n))
    rw [ih]

theorem mul (a b : D) : R.mul a b = U.mulFn a b := ((U.mul_iff a b _).mp rfl).symm

theorem pow_eval (x : Term) (n : Nat) (σ : Val D) (hi : R.graphs.Induction)
    (e : R.one = U.emb 1) :
    R.eval σ (powTerm x n) = Scan.power ⟨D,R.graphs,U,hi⟩ (R.eval σ x) n := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [powTerm, Ops.eval, ih, mul R U]
    rfl

include hd

theorem limit_eval (σ : Val D) (hi : R.graphs.Induction) :
    R.eval σ limitTerm = scanLimit ⟨D,R.graphs,U,hi⟩ (σ 3) := by
  have e : R.one = U.emb 1 := hd.succ_zero.symm.trans (num_eval R U 1 σ)
  rw [limitTerm,Ops.eval, mul R U,num_eval R U,pow_eval R U _ _ _ hi e]
  rfl

theorem constants_iff (σ : Val D) (n : Nat) (a : Formula) (P : Prop)
    (h : ∀ τ : Val D, τ 2 = σ 2 → τ 3 = σ 3 → (∀ i < n, τ (4+i) = U.emb i) →
      (R.sat τ a ↔ P)) : R.sat σ (constants n a) ↔ P := by
  induction n generalizing a with
  | zero => exact h σ rfl rfl (by simp)
  | succ n ih =>
    rw [constants]
    apply ih
    intro τ h2 h3 hτ
    rw [bind_sat R _ _ _ (num_omits _ _) _ hd.refl,num_eval R U]
    apply h
    · rw [set_other (by omega : 2 ≠ 4+n),h2]
    · rw [set_other (by omega : 3 ≠ 4+n),h3]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · rw [set_other (by omega : 4+i ≠ 4+n),hτ i hlt]
      · exact set_self ..

end Inline

/-- Equivalent in all discrete arithmetic structures with bounded
    induction, with no extra parameters supplied by the assignment. -/
theorem IsBounded.functional {t : Graph.Test} (h : IsBounded t scanLimit) :
    ∃ b : Formula, b.bounded = true ∧
      ∀ {D : Type} (R : Ops D), R.Discrete → R.Induction → ∀ σ : Val D,
        (R.sat σ b ↔ R.sat σ (translate t.check)) := by
  obtain ⟨a,ha,_,_,s⟩ := h
  refine ⟨Inline.compile a,(Inline.compile_bounded a).trans ha,?_⟩
  intro D R hd hi σ
  letI : Nonempty D := ⟨R.zero⟩
  let m : Model := ⟨D,R.graphs,ringOps hd.models,hi.graphs⟩
  apply Inline.constants_iff R hd m.R
  intro τ h2 h3 hτ
  rw [Inline.bind_sat R _ _ _ Inline.limit_omits _ hd.refl,
    Inline.limit_eval R hd m.R _ hi.graphs,translate_sat,translate_sat]
  let ρ := set τ 21 (scanLimit m (τ 3))
  have e2 : ρ 2 = σ 2 := by simp [ρ,h2]
  have e3 : ρ 3 = σ 3 := by simp [ρ,h3]
  have hc : (capped scanLimit).sat m ρ (ρ 2,ρ 3) := by
    refine ⟨⟨rfl,rfl,?_⟩,?_⟩
    · intro i hi
      exact (set_other (by omega : 4+i ≠ 21) _ _).trans (hτ i hi)
    · change ρ 21 = scanLimit m (ρ 3)
      simp [ρ]
  apply (s m ρ hc).symm.trans
  apply R.graphs.sat_free
  intro i hfree
  by_cases e : i = 2
  · exact e ▸ e2
  by_cases f : i = 3
  · exact f ▸ e3
  exact (hfree (t.fresh i e f)).elim

end SIT.UniformB
