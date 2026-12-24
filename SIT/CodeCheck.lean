import SIT.Bound
import SIT.Checker
import SIT.Decode

/-!
# A numerical Hilbert proof checker

Both inputs must decode successfully. The specification relates an executable
Boolean test on Lean naturals to the external proof relation in `SIT.Bound`.
No arithmetic representability assumption is used.
-/

namespace SIT.Checker
open Decode Words

variable {b : List Fm} {p a a' : Nat} {A : Fm}

/-- Check whether `p` is the code of a proof whose final formula has code `a`. -/
def checkCode (b : List Fm) (p a : Nat) : Bool :=
  match decodeProof p, decodeFormula a with
  | some r, some C => checkProof b r C
  | _, _ => false

@[simp] theorem checkCode_encode (b r : List Fm) (A : Fm) :
    checkCode b (proofCode r) (code A) = checkProof b r A := by
  simp only [checkCode, decodeProof_code, decodeFormula_code]

theorem checkCode_iff : checkCode b p a = true ↔ Bound.Check b p a := by
  constructor
  · intro h
    cases hp : decodeProof p with
    | none => simp [checkCode, hp] at h
    | some r =>
      cases ha : decodeFormula a with
      | none => simp [checkCode, hp, ha] at h
      | some C =>
        simp only [checkCode, hp, ha] at h
        obtain ⟨q, rfl, hd⟩ := checkProof_iff.mp h
        exact ⟨q, C, decodeProof_iff.mp hp, decodeFormula_iff.mp ha, hd⟩
  · rintro ⟨q, C, rfl, rfl, hd⟩
    rw [checkCode_encode]
    exact checkProof_iff.mpr ⟨q, rfl, hd⟩

theorem checkCode_unique (h : checkCode b p a = true) (h' : checkCode b p a' = true) :
    a = a' := by
  obtain ⟨r, C, hp, rfl, _⟩ := checkCode_iff.mp h
  obtain ⟨r', C', hp', rfl, _⟩ := checkCode_iff.mp h'
  have he := proofCode_inj (hp.trans hp'.symm)
  have hc := congrArg List.getLast? he
  simp at hc
  exact congrArg code hc

/-- The final formula has strictly fewer bits than the entire proof. -/
theorem checkCode_lt (h : checkCode b p a = true) : a < p := by
  obtain ⟨q, C, rfl, rfl, _⟩ := checkCode_iff.mp h
  apply Nat.lt_of_lt_of_le (code_bounds C).2
  apply Nat.le_trans _ (Bound.proofCode_cost (q ++ [C])).1
  apply Nat.pow_le_pow_right (by decide)
  rw [Replay.cost_append, Replay.cost_single, weight]
  omega

theorem provable_iff_code : Provable b A ↔ ∃ p, checkCode b p (code A) = true := by
  simp only [checkCode_iff, Bound.provable_iff_check]

instance (b : List Fm) (p a : Nat) : Decidable (Bound.Check b p a) :=
  decidable_of_iff (checkCode b p a = true) checkCode_iff

end SIT.Checker
