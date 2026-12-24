import SIT.Semantics
import SIT.Standard

/-!
# Absoluteness of bounded formulas

The copy of the natural numbers in a structure with a standard initial
segment reflects every bounded formula on parameters from that copy.
Only the values assigned to free variables have to agree.
-/

namespace SIT.Semantics.Standard

open Form

variable {D : Type} {M : Str D} (s : Standard M)

theorem emb_iff (n m : Nat) : s.emb n = s.emb m ↔ n = m :=
  ⟨s.inj, congrArg s.emb⟩

theorem atomic_absolute (a : Atom) {σ : Val D} {τ : Arithmetic.Val}
    (agree : ∀ i ∈ a.vars, σ i = s.emb (τ i)) :
    M.atomic σ a ↔ Arithmetic.atomSat τ a := by
  cases a <;> simp [Atom.vars] at agree <;>
    simp [Str.atomic, Arithmetic.atomSat, agree, s.zero, s.succ, s.add,
      s.mul, s.le, s.emb_iff, eq_comm]

/-- A bounded quantifier with a standard upper bound cannot range over
    extra elements of M. The distinctness check on the binder and its
    bound is essential to this step. -/
theorem absolute {a : Fm} (ha : a.bounded = true) {σ : Val D} {τ : Arithmetic.Val}
    (agree : ∀ i, ¬ a.Fresh i → σ i = s.emb (τ i)) :
    M.sat σ a ↔ Arithmetic.sat τ a := by
  induction a generalizing σ τ with
  | atom a =>
    exact s.atomic_absolute a (fun i hi => agree i (fun hf => hf hi))
  | hole i => cases i
  | all x a _ => cases ha
  | neg a ih => exact not_congr (ih ha agree)
  | imp a b ia ib | iff a b ia ib =>
    have h := Bool.and_eq_true_iff.mp ha
    have ha' := ia h.1 (σ := σ) (τ := τ) (fun i hi => agree i (fun hf => hi hf.1))
    have hb' := ib h.2 (σ := σ) (τ := τ) (fun i hi => agree i (fun hf => hi hf.2))
    simp only [Str.sat, Arithmetic.sat, ha', hb']
  | bd x y a ih =>
    simp only [bounded, Bool.and_eq_true, bne_iff_ne] at ha
    have hy : σ y = s.emb (τ y) := agree y (fun hf => hf.1 rfl)
    have body (m : Nat) :
        M.sat (set σ x (s.emb m)) a ↔ Arithmetic.sat (Arithmetic.set τ x m) a := by
      apply ih ha.2
      intro i hi
      by_cases e : i = x
      · simp [e]
      · rw [set_other e, Arithmetic.set_other e]
        exact agree i (fun hf => hi (Or.resolve_left hf.2 e))
    simp only [Str.sat, Arithmetic.sat, set_other (Ne.symm ha.1),
      Arithmetic.set_other (Ne.symm ha.1), hy]
    constructor
    · intro h m hm
      exact (body m).mp (h (s.emb m) ((s.le m _).mpr hm))
    · intro h z hz
      obtain ⟨m, hm, rfl⟩ := s.small z _ hz
      exact (body m).mpr (h m hm)

end SIT.Semantics.Standard
