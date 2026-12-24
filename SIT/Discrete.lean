import SIT.Semantics

/-!
# Relational axioms of discrete arithmetic in a functional semiring

The functional hypotheses are a nontrivial additively cancellative
commutative semiring, with linear natural order and least positive
element one. Multiplicative order reflection, proper successors and
predecessors are consequences.
-/

namespace SIT.Functional

structure Ops (D : Type) where
  zero : D
  one : D
  add : D → D → D
  mul : D → D → D
  le : D → D → Prop

namespace Ops
open Semantics

variable {D : Type}

def succ (R : Ops D) (d : D) := R.add d R.one

def graphs (R : Ops D) : Str D where
  zero x := x = R.zero
  succ x y := R.succ x = y
  add x y z := R.add x y = z
  mul x y z := R.mul x y = z
  le := R.le

structure Discrete (R : Ops D) : Prop where
  add_zero (x : D) : R.add x R.zero = x
  mul_zero (x : D) : R.mul x R.zero = R.zero
  mul_one (x : D) : R.mul x R.one = x
  add_comm (x y : D) : R.add x y = R.add y x
  mul_comm (x y : D) : R.mul x y = R.mul y x
  add_assoc (x y z : D) : R.add (R.add x y) z = R.add x (R.add y z)
  mul_assoc (x y z : D) : R.mul (R.mul x y) z = R.mul x (R.mul y z)
  mul_add (x y z : D) : R.mul x (R.add y z) = R.add (R.mul x y) (R.mul x z)
  add_cancel {x y z : D} : R.add x z = R.add y z → x = y
  one_ne_zero : R.one ≠ R.zero
  le_iff (x y : D) : R.le x y ↔ ∃ z, R.add x z = y
  antisymm {x y : D} : R.le x y → R.le y x → x = y
  total (x y : D) : R.le x y ∨ R.le y x
  one_le {x : D} : x ≠ R.zero → R.le R.one x

namespace Discrete

variable {R : Ops D} (h : R.Discrete) {x y z : D}
include h

theorem zero_add (x : D) : R.add R.zero x = x :=
  (h.add_comm _ _).trans (h.add_zero _)

theorem succ_zero : R.succ R.zero = R.one := h.zero_add _

theorem least (x : D) : R.le R.zero x := (h.le_iff _ _).mpr ⟨x, h.zero_add _⟩

theorem refl (x : D) : R.le x x := (h.le_iff _ _).mpr ⟨R.zero, h.add_zero _⟩

theorem trans (a : R.le x y) (b : R.le y z) : R.le x z := by
  obtain ⟨u,rfl⟩ := (h.le_iff _ _).mp a
  obtain ⟨v,rfl⟩ := (h.le_iff _ _).mp b
  exact (h.le_iff _ _).mpr ⟨R.add u v, (h.add_assoc _ _ _).symm⟩

theorem add_le (x y z : D) : R.le x y ↔ R.le (R.add x z) (R.add y z) := by
  rw [h.le_iff, h.le_iff]
  apply exists_congr
  intro v
  rw [h.add_assoc, h.add_comm z v, ← h.add_assoc]
  exact ⟨fun e => congrArg (fun x => R.add x z) e, h.add_cancel⟩

theorem succ_gt (x : D) : ¬ R.le (R.succ x) x := by
  intro g
  have hz : R.le R.one R.zero := (h.add_le _ _ x).mpr (by
    rw [h.zero_add, h.add_comm]
    exact g)
  exact h.one_ne_zero (h.antisymm hz (h.least _))

theorem succ_ne_zero (x : D) : R.succ x ≠ R.zero := by
  intro e
  exact h.succ_gt x (e.symm ▸ h.least x)

theorem predecessor (e : x ≠ R.zero) : ∃ y, R.succ y = x := by
  obtain ⟨y,hy⟩ := (h.le_iff _ _).mp (h.one_le e)
  exact ⟨y, (h.add_comm _ _).trans hy⟩

theorem discrete (e : ¬ R.le y x) : R.le (R.succ x) y := by
  obtain ⟨u,rfl⟩ := (h.le_iff _ _).mp ((h.total _ _).resolve_right e)
  have hn : u ≠ R.zero := by
    intro hu
    rw [hu,h.add_zero] at e
    exact e (h.refl _)
  rw [succ, h.add_comm, h.add_comm x u]
  exact (h.add_le _ _ _).mp (h.one_le hn)

theorem mul_mono (z : D) (e : R.le x y) : R.le (R.mul x z) (R.mul y z) := by
  obtain ⟨v, rfl⟩ := (h.le_iff _ _).mp e
  rw [h.mul_comm x z, h.mul_comm _ z, h.mul_add]
  exact (h.le_iff _ _).mpr ⟨_,rfl⟩

theorem mul_reflect (hn : z ≠ R.zero) (e : R.le (R.mul x z) (R.mul y z)) :
    R.le x y := by
  apply Classical.byContradiction
  intro hxy
  have hs := h.trans (h.mul_mono z (h.discrete hxy)) e
  rw [succ,h.mul_comm _ z,h.mul_add,h.mul_one,h.mul_comm z y] at hs
  have hl : R.le (R.succ (R.mul y z)) (R.add (R.mul y z) z) := by
    rw [succ, h.add_comm, h.add_comm (R.mul y z) z]
    exact (h.add_le _ _ _).mp (h.one_le hn)
  exact h.succ_gt _ (h.trans hl hs)

omit h in
private theorem close_valid {a : Fm} (ha : R.graphs.Valid a) :
    R.graphs.Valid (Arithmetic.close a) := by
  have aux (xs : List Nat) : R.graphs.Valid (xs.foldr Form.all a) := by
    induction xs with
    | nil => exact ha
    | cons x xs ih => exact fun σ n => ih (set σ x n)
  exact aux _

/-- Every functional model has the finite relational axioms, with no
    appeal to induction. Each closed axiom is checked at a free valuation. -/
theorem models : R.graphs.Models Arithmetic.base := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  apply close_valid
  simp only [List.mem_append] at hb
  rcases hb with ((hb|hb)|hb)|hb
  · -- Existence and functionality of all four graphs.
    change b ∈ [_,_,_,_,_,_,_,_] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro σ
    · rw [Str.sat_ex]
      exact ⟨R.zero,rfl⟩
    · exact fun e f => Eq.trans e (Eq.symm f)
    · rw [Str.sat_ex]
      exact ⟨R.succ (σ 0),rfl⟩
    · exact fun e f => Eq.trans (Eq.symm e) f
    · rw [Str.sat_ex]
      exact ⟨R.add (σ 0) (σ 1),rfl⟩
    · exact fun e f => Eq.trans (Eq.symm e) f
    · rw [Str.sat_ex]
      exact ⟨R.mul (σ 0) (σ 1),rfl⟩
    · exact fun e f => Eq.trans (Eq.symm e) f
  · -- Semiring identities.
    change b ∈ [_,_,_,_,_,_,_,_,_] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro σ
    · change σ 0 = R.zero → R.add (σ 1) (σ 0) = σ 1
      intro hz
      rw [hz,h.add_zero]
    · change σ 0 = R.zero → R.mul (σ 1) (σ 0) = σ 0
      intro hz
      rw [hz,h.mul_zero]
    · change σ 0 = R.zero → R.succ (σ 0) = σ 1 → R.mul (σ 2) (σ 1) = σ 2
      intro hz hs
      rw [← hs,hz,h.succ_zero,h.mul_one]
    · change σ 0 = R.zero → R.succ (σ 0) = σ 1 →
        (R.succ (σ 2) = σ 3 ↔ R.add (σ 2) (σ 1) = σ 3)
      intro hz hs
      rw [← hs,hz,h.succ_zero]
      exact Iff.rfl
    · exact fun e => (h.add_comm (σ 1) (σ 0)).trans e
    · exact fun e => (h.mul_comm (σ 1) (σ 0)).trans e
    · change R.add (σ 0) (σ 1) = σ 3 → R.add (σ 3) (σ 2) = σ 4 →
        R.add (σ 1) (σ 2) = σ 5 → R.add (σ 0) (σ 5) = σ 4
      intro e f g
      rw [← g,← f,← e,h.add_assoc]
    · change R.mul (σ 0) (σ 1) = σ 3 → R.mul (σ 3) (σ 2) = σ 4 →
        R.mul (σ 1) (σ 2) = σ 5 → R.mul (σ 0) (σ 5) = σ 4
      intro e f g
      rw [← g,← f,← e,h.mul_assoc]
    · change R.add (σ 1) (σ 2) = σ 3 → R.mul (σ 0) (σ 1) = σ 4 →
        R.mul (σ 0) (σ 2) = σ 5 → R.add (σ 4) (σ 5) = σ 6 →
        R.mul (σ 0) (σ 3) = σ 6
      intro e f g k
      rw [← e,← k,← f,← g,h.mul_add]
  · -- Linear order, differences and successor.
    change b ∈ [_,_,_,_,_,_,_,_,_,_,_] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro σ
    · exact fun e f => h.succ_ne_zero (σ 1) (Eq.trans f e)
    · exact fun e f => h.add_cancel (Eq.trans e (Eq.symm f))
    · change σ 0 ≠ R.zero → R.graphs.sat σ (Form.ex 1 (.atom (.succ 1 0)))
      rw [Str.sat_ex]
      exact h.predecessor
    · change σ 0 = R.zero → R.le (σ 0) (σ 1)
      intro e
      rw [e]
      exact h.least _
    · exact h.refl (σ 0)
    · exact h.antisymm
    · exact h.trans
    · exact (h.total (σ 0) (σ 1)).resolve_left
    · change R.le (σ 0) (σ 1) ↔ R.graphs.sat σ (Form.ex 2 (.atom (.add 0 2 1)))
      rw [Str.sat_ex]
      exact h.le_iff _ _
    · change R.succ (σ 0) = σ 1 → ¬R.le (σ 1) (σ 0)
      intro e
      rw [← e]
      exact h.succ_gt _
    · change R.succ (σ 0) = σ 1 → ¬R.le (σ 2) (σ 0) → R.le (σ 1) (σ 2)
      intro e
      rw [← e]
      exact h.discrete
  · -- Compatibility with addition and multiplication.
    change b ∈ [_,_,_] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl|rfl|rfl <;> intro σ
    · change R.add (σ 0) (σ 2) = σ 3 → R.add (σ 1) (σ 2) = σ 4 →
        (R.le (σ 0) (σ 1) ↔ R.le (σ 3) (σ 4))
      intro e f
      rw [← e,← f]
      exact h.add_le _ _ _
    · change R.mul (σ 0) (σ 2) = σ 3 → R.mul (σ 1) (σ 2) = σ 4 →
        R.le (σ 0) (σ 1) → R.le (σ 3) (σ 4)
      intro e f
      rw [← e,← f]
      exact h.mul_mono _
    · change σ 2 ≠ R.zero → R.mul (σ 0) (σ 2) = σ 3 → R.mul (σ 1) (σ 2) = σ 4 →
        R.le (σ 3) (σ 4) → R.le (σ 0) (σ 1)
      intro hn e f
      rw [← e,← f]
      exact h.mul_reflect hn

end Discrete
end Ops
end SIT.Functional

