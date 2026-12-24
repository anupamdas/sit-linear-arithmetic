import SIT.FragBuss

/-!
# The old language as a literal sublanguage

The interpretation of MSP is an unused field in a plain model. The
invariance theorems below allow it to be replaced by any function.
No shift laws or instances of induction with MSP occur in PlainModel.
-/
namespace SIT.FragBuss
open Semantics

def Term.plain : Term → Bool
  | .msp .. => false
  | .zero | .one | .var _ => true
  | .succ s | .half s | .len s => s.plain
  | .add s t | .mul s t => s.plain && t.plain

def Formula.plain : Formula → Bool
  | .eq s t | .le s t => s.plain && t.plain
  | .imp a b | .iff a b => a.plain && b.plain
  | .neg a | .all _ a | .ex _ a => a.plain
  | .ball _ t a | .bex _ t a => t.plain && a.plain

namespace Ops
variable {D : Type} (R : Ops D) (f : D → D → D)

def withMSP : Ops D := {R with msp := f}

theorem eval_plain (σ : Val D) {t : Term} (ht : t.plain = true) :
    (R.withMSP f).eval σ t = R.eval σ t := by
  induction t with
  | msp => contradiction
  | var | zero | one => rfl
  | len _ ih | half _ ih | succ _ ih => rw [eval,eval,ih ht]; rfl
  | add _ _ ih jh | mul _ _ ih jh =>
    simp only [Term.plain,Bool.and_eq_true] at ht
    rw [eval,eval,ih ht.1,jh ht.2]; rfl

theorem sat_plain (σ : Val D) {a : Formula} (ha : a.plain = true) :
    (R.withMSP f).sat σ a ↔ R.sat σ a := by
  induction a generalizing σ with
  | eq | le =>
    simp only [Formula.plain,Bool.and_eq_true] at ha
    simp only [sat,fun τ => R.eval_plain f τ ha.1,fun τ => R.eval_plain f τ ha.2]
    first | rfl | done
  | neg _ ih | all _ _ ih | ex _ _ ih =>
    simp only [sat, fun τ => ih τ ha]
  | imp _ _ ih jh | iff _ _ ih jh =>
    simp only [Formula.plain,Bool.and_eq_true] at ha
    simp only [sat,ih σ ha.1,jh σ ha.2]
  | ball _ _ _ ih | bex _ _ _ ih =>
    simp only [Formula.plain,Bool.and_eq_true] at ha
    simp only [sat,fun τ => R.eval_plain f τ ha.1,fun τ => ih τ ha.2]
    rfl

def PlainInduction (i : Nat) : Prop :=
  ∀ a : Formula, a.plain = true → a.test i = true → ∀ (x : Nat) (σ : Val D),
    R.sat (set σ x R.zero) a →
    (∀ d, R.sat (set σ x d) a → R.sat (set σ x (R.succ d)) a) →
    ∀ d, R.sat (set σ x d) a

structure PlainModel (i : Nat) : Prop where
  discrete : R.Discrete
  half_iff (x y : D) : x = R.half y ↔ R.add x x = y ∨ R.succ (R.add x x) = y
  len_zero : R.len R.zero = R.zero
  len_one : R.len R.one = R.one
  len_even (x : D) : x ≠ R.zero → R.len (R.add x x) = R.succ (R.len x)
  len_odd (x : D) : R.len (R.succ (R.add x x)) = R.succ (R.len x)
  len_mono {x y : D} : R.le x y → R.le (R.len x) (R.len y)
  ind : R.PlainInduction i

variable {R} {i : Nat}

theorem Models.plain (H : R.Models i) : R.PlainModel i :=
  ⟨H.discrete,H.half_iff,H.len_zero,H.len_one,H.len_even,H.len_odd,H.len_mono,
    fun a _ => H.ind a⟩

theorem PlainModel.change (H : R.PlainModel i) : (R.withMSP f).PlainModel i := by
  refine ⟨H.discrete,H.half_iff,H.len_zero,H.len_one,H.len_even,H.len_odd,H.len_mono,?_⟩
  intro a old ht x σ
  simp only [fun τ => R.sat_plain f τ old]
  exact H.ind a old ht x σ

/-- A convenient rule for using exactly one old induction instance. -/
theorem PlainModel.induct (H : R.PlainModel i) (hi : 1 ≤ i)
    (a : Formula) (ha : a.plain = true) (ht : a.test 1 = true) (σ : Val D)
    (P : D → Prop) (e : ∀ y, R.sat (set σ 0 y) a ↔ P y)
    (base : P R.zero) (step : ∀ y, P y → P (R.succ y)) (x : D) : P x := by
  apply (e x).mp
  exact H.ind a ha (Formula.mono hi ht) 0 σ ((e _).mpr base)
    (fun y h => (e _).mpr (step y ((e _).mp h))) x

end Ops
end SIT.FragBuss
