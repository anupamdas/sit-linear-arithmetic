import SIT.Division
import SIT.Order

/-!
# Concatenating fixed-width blocks in arithmetic models

A block at scale s has a low payload a < s and an arbitrary high payload b.
The scale of a concatenation is the product of the two scales. Only the
existence of a split uses bounded induction, through division with remainder.
-/

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D} (R : RingOps M)
variable {s t a b c d : D}

def block (s a b : D) := R.addFn a (R.mulFn s b)

theorem block_lt (ha : R.LT a s) (hb : R.LT b t) :
    R.LT (R.block s a b) (R.mulFn s t) := by
  have hu := R.mul_le_mul_left s (R.discrete hb)
  rw [R.mul_add, R.mul_one, R.add_comm] at hu
  exact R.lt_of_lt_of_le ((R.add_lt a s _).mpr ha) hu

theorem block_assoc (s t a b c : D) :
    R.block (R.mulFn s t) (R.block s a b) c = R.block s a (R.block t b c) := by
  unfold block
  rw [R.add_assoc, R.mul_add, R.mul_assoc]

theorem block_division (s a b : D) : R.block s a b = R.addFn (R.mulFn b s) a := by
  rw [block, R.add_comm, R.mul_comm]

theorem block_unique (ha : R.LT a s) (hc : R.LT c s)
    (h : R.block s a b = R.block s c d) : a = c ∧ b = d := by
  rw [R.block_division, R.block_division] at h
  exact (R.division_unique h ha hc).symm

theorem block_lt_iff (ha : R.LT a s) :
    R.LT (R.block s a b) (R.mulFn s t) ↔ R.LT b t := by
  refine ⟨?_, R.block_lt ha⟩
  intro h htb
  exact h (R.trans (R.mul_le_mul_left s htb) (R.le_add_left _ _))

theorem block_split (ind : M.Induction) (hs : s ≠ R.emb 0) (ha : R.LT a (R.mulFn s t)) :
    ∃ b c, R.LT b s ∧ R.LT c t ∧ a = R.block s b c := by
  obtain ⟨c, b, he, hb⟩ := R.division ind a s hs
  have eq : a = R.block s b c := by rw [R.block_division, he]
  exact ⟨b, c, hb, (R.block_lt_iff hb).mp (eq ▸ ha), eq⟩

end SIT.Semantics.RingOps
