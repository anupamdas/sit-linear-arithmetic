import SIT.FragWordBase

/-!
# Binary lengths and the bounded graph for powers of two

The length operation satisfies the basic laws of smash-free arithmetic.
Only the induction instance for a length comparison is used to obtain
the cuts. No total exponentiation function occurs. The binary power graph
has a unique value at each position through the length of a given input.
-/

namespace SIT.FragLength
open Semantics

variable {D : Type} {M : Str D}

structure Len (R : RingOps M) where
  len : D → D
  zero : len (R.emb 0) = R.emb 0
  one : len (R.emb 1) = R.emb 1
  even (x : D) : x ≠ R.emb 0 → len (R.mulFn (R.emb 2) x) = R.addFn (len x) (R.emb 1)
  odd (x : D) : len (R.addFn (R.mulFn (R.emb 2) x) (R.emb 1)) = R.addFn (len x) (R.emb 1)
  mono {x y : D} : M.le x y → M.le (len x) (len y)

namespace Len
variable {R : RingOps M} (L : Len R)

/-- One instance of open induction in the expanded language. -/
def Open : Prop :=
  ∀ j, M.le (L.len (R.emb 0)) j →
    (∀ z, M.le (L.len z) j → M.le (L.len (R.addFn z (R.emb 1))) j) →
    ∀ z, M.le (L.len z) j

/-- A number p is the first number of length j+1. -/
def Jump (j p : D) : Prop :=
  (∃ z, R.addFn z (R.emb 1) = p ∧ L.len z = j) ∧ L.len p = R.addFn j (R.emb 1)

variable {i j x y p q : D}

theorem jump_bounded (j p : D) : L.Jump j p ↔
    (∃ z, M.le z p ∧ R.addFn z (R.emb 1) = p ∧ L.len z = j) ∧
      L.len p = R.addFn j (R.emb 1) := by
  constructor
  · rintro ⟨⟨z,h,e⟩,k⟩
    exact ⟨⟨z,(R.le_iff _ _).mpr ⟨_,h⟩,h,e⟩,k⟩
  · rintro ⟨⟨z,_,h,e⟩,k⟩
    exact ⟨⟨z,h,e⟩,k⟩

theorem zero_iff (x : D) : L.len x = R.emb 0 ↔ x = R.emb 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    have le := L.mono ((R.one_le_iff x).mpr ne)
    rw [L.one, h] at le
    exact R.one_pos le
  · rintro rfl
    exact L.zero

theorem len_step_le (x : D) :
    M.le (L.len (R.addFn x (R.emb 1))) (R.addFn (L.len x) (R.emb 1)) := by
  by_cases h : x = R.emb 0
  · rw [h, L.zero, R.zero_add, L.one]
    exact R.refl _
  rw [← L.even _ h, R.two_mul]
  exact L.mono ((R.add_le_left _ _ _).mpr ((R.one_le_iff _).mpr h))

theorem strict_of_length (h : R.LT (L.len x) (L.len y)) : R.LT x y :=
  fun e => h (L.mono e)

theorem jump_zero : L.Jump (R.emb 0) (R.emb 1) :=
  ⟨⟨_,R.zero_add _, L.zero⟩, L.one.trans (R.zero_add _).symm⟩

variable {L}

theorem Jump.ne_zero (h : L.Jump j p) : p ≠ R.emb 0 := by
  obtain ⟨⟨z,rfl,_⟩,_⟩ := h
  exact (R.pos_iff _).mp (R.lt_of_le_of_lt (R.least z) (R.lt_succ _))

theorem Jump.boundary (h : L.Jump j p) (x : D) :
    R.LT x p ↔ M.le (L.len x) j := by
  constructor
  · rintro e
    obtain ⟨⟨z,rfl,rfl⟩,_⟩ := h
    exact L.mono ((R.lt_succ_iff _ _).mp e)
  · intro e
    apply L.strict_of_length
    rw [h.2]
    exact (R.lt_succ_iff _ _).mpr e

theorem Jump.le_iff (h : L.Jump j p) (x : D) :
    M.le p x ↔ R.LT j (L.len x) := by
  have e := not_congr (h.boundary x)
  exact (Classical.not_not.symm.trans e)

theorem Jump.unique (h : L.Jump j p) (k : L.Jump j q) : p = q := by
  refine R.antisymm ((h.le_iff _).mpr ?_) ((k.le_iff _).mpr ?_)
  · rw [k.2]
    exact R.lt_succ _
  · rw [h.2]
    exact R.lt_succ _

theorem Jump.lt_iff (h : L.Jump i p) (k : L.Jump j q) :
    R.LT p q ↔ R.LT i j := by
  rw [k.boundary,h.2,R.lt_iff i j]

theorem Jump.index_le (h : L.Jump i p) (k : L.Jump j q) :
    M.le p q ↔ M.le i j := by
  rw [h.le_iff,k.2,R.lt_succ_iff]

theorem Jump.double (h : L.Jump j p) :
    L.Jump (R.addFn j (R.emb 1)) (R.mulFn (R.emb 2) p) := by
  refine ⟨?_, (L.even _ h.ne_zero).trans (congrArg (fun v => R.addFn v (R.emb 1)) h.2)⟩
  obtain ⟨⟨z,rfl,rfl⟩,_⟩ := h
  refine ⟨_,?_,L.odd z⟩
  rw [R.add_assoc, R.mul_add, R.mul_one,R.add_emb]

theorem Jump.upper (h : L.Jump j p) (le : M.le j (L.len x)) :
    M.le p (R.addFn (R.mulFn (R.emb 2) x) (R.emb 1)) := by
  rw [h.le_iff, L.odd, R.lt_succ_iff]
  exact le

variable (L)

theorem jump_exists (ho : L.Open) (le : M.le j (L.len x)) :
    ∃ p, L.Jump j p := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ z, M.le (L.len z) j := by
    apply ho j (by rw [L.zero]; exact R.least _)
    intro z hz
    apply Classical.byContradiction
    intro ne
    have b := R.trans (L.len_step_le z) ((R.add_le _ _ _).mpr hz)
    have e := R.antisymm b (R.discrete ne)
    have eq := (R.add_le _ _ _).mp (e ▸ L.len_step_le z :
      M.le (R.addFn j (R.emb 1)) (R.addFn (L.len z) (R.emb 1)))
    exact bad ⟨_,⟨z,rfl,R.antisymm hz eq⟩,e⟩
  have e := all (R.addFn (R.mulFn (R.emb 2) x) (R.emb 1))
  rw [L.odd] at e
  exact R.lt_succ _ (R.trans e le)

theorem jump_total (ho : L.Open) (le : M.le j (L.len x)) :
    ∃ p, M.le p (R.addFn (R.mulFn (R.emb 2) x) (R.emb 1)) ∧ L.Jump j p ∧
      ∀ q, L.Jump j q → q = p := by
  obtain ⟨p,h⟩ := L.jump_exists ho le
  exact ⟨p,h.upper le,h,fun _ k => k.unique h⟩

variable {L}

theorem Jump.halve (h : L.Jump (R.addFn j (R.emb 1)) p) (ho : L.Open) :
    ∃ q, L.Jump j q ∧ R.mulFn (R.emb 2) q = p := by
  have le : M.le j (L.len p) := by
    rw [h.2]
    exact R.trans (R.le_add_right _ _) (R.le_add_right _ _)
  obtain ⟨q,hq⟩ := L.jump_exists ho le
  exact ⟨q,hq,hq.double.unique h⟩

/-- Exact interval for any element of length j+1. -/
theorem Jump.interval (h : L.Jump j p) :
    L.len x = R.addFn j (R.emb 1) ↔ M.le p x ∧ R.LT x (R.mulFn (R.emb 2) p) := by
  rw [h.le_iff, h.double.boundary, R.lt_iff]
  exact ⟨fun e => ⟨e ▸ R.refl _, e ▸ R.refl _⟩,fun e => R.antisymm e.2 e.1⟩

end Len
end SIT.FragLength
