import SIT.Reduction

/-!
# The quantifiers in the standard-number bound matter

For two fixed sentences an existential external polynomial bound alone
carries exactly the information of a metatheoretic implication. The
reverse implication below chooses a single standard proof of the target.
That choice cannot be used as an internal replay construction.
-/
namespace SIT

open Words Bound

def External (b : List Fm) (A B : Fm) : Prop :=
  ∃ d : Nat, ∀ p, Check b p (code A) → ∃ q ≤ (p + 2)^d, Check b q (code B)

theorem external_iff (b : List Fm) (A B : Fm) :
    External b A B ↔ (Provable b A → Provable b B) := by
  constructor
  · rintro ⟨_,h⟩ ha
    obtain ⟨p,hp⟩ := provable_iff_check.mp ha
    obtain ⟨q,_,hq⟩ := h p hp
    exact provable_iff_check.mpr ⟨q,hq⟩
  · intro h
    by_cases ha : Provable b A
    · obtain ⟨q,hq⟩ := provable_iff_check.mp (h ha)
      refine ⟨q,fun p _ => ⟨q, ?_, hq⟩⟩
      exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
        (Nat.pow_le_pow_left (by omega) _)
    · exact ⟨0,fun p hp => False.elim (ha (provable_iff_check.mpr ⟨p,hp⟩))⟩

theorem external_from_literals (s : Reduction.Presentation) (h : s.Reflects) (A : Fm) :
    External Arithmetic.base A (s.box A) :=
  (external_iff _ _ _).mpr (s.d1 h)

end SIT
