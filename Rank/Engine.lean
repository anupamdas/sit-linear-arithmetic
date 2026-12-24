import Blocks.Direct
import Rank.Gaps
import SIT.SharpSIT

/-!
# Semiring notation for arbitrary functional models

This synonym carries the operations of the original model. In
particular the variables of the interval proofs below are elements
of that model. No identification of the small numbers with Nat is made.
-/

namespace Rank

open SIT SIT.FragBuss

structure Engine where
  D : Type
  O : Ops D
  b : O.Basic
  poly : Blocks.PInduction O

namespace Engine

def X (m : Engine) := m.D
abbrev R (m : Engine) : Ops m.X := m.O
abbrev basic (m : Engine) : m.R.Basic := m.b
abbrev disc (m : Engine) := m.basic.discrete

noncomputable section

instance (m : Engine) : CommSemiring m.X where
  add := m.R.add
  mul := m.R.mul
  zero := m.R.zero
  one := m.R.one
  add_assoc := m.disc.add_assoc
  add_comm := m.disc.add_comm
  mul_assoc := m.disc.mul_assoc
  mul_comm := m.disc.mul_comm
  add_zero := m.disc.add_zero
  zero_add := m.disc.zero_add
  mul_one := m.disc.mul_one
  mul_zero := m.disc.mul_zero
  one_mul x := (m.disc.mul_comm _ _).trans (m.disc.mul_one x)
  zero_mul x := (m.disc.mul_comm _ _).trans (m.disc.mul_zero x)
  left_distrib := m.disc.mul_add
  right_distrib x y z := by
    exact (m.disc.mul_comm _ _).trans ((m.disc.mul_add ..).trans
      (congr (congrArg m.R.add (m.disc.mul_comm _ _)) (m.disc.mul_comm _ _)))
  nsmul := @nsmulRec m.X ⟨m.R.zero⟩ ⟨m.R.add⟩

instance (m : Engine) : LinearOrder m.X where
  le := m.R.le
  lt x y := ¬ m.R.le y x
  le_refl := m.disc.refl
  le_trans _ _ _ := m.disc.trans
  le_antisymm _ _ := m.disc.antisymm
  le_total := m.disc.total
  lt_iff_le_not_le x y := ⟨fun h => ⟨(m.disc.total x y).resolve_right h,h⟩,fun h => h.2⟩
  toDecidableLE := fun _ _ => Classical.propDecidable _

instance (m : Engine) : IsStrictOrderedRing m.X where
  exists_pair_ne := ⟨1,0,m.disc.one_ne_zero⟩
  zero_le_one := m.disc.least _
  add_le_add_left x y h z := by
    rw [add_comm z,add_comm z]
    exact (m.disc.add_le _ _ _).mp h
  le_of_add_le_add_left x y z h := by
    rw [add_comm x,add_comm x] at h
    exact (m.disc.add_le _ _ _).mpr h
  mul_lt_mul_of_pos_right _ _ _ h c e := h (m.disc.mul_reflect (ne_of_gt c) e)
  mul_lt_mul_of_pos_left x y z h c := by
    rw [mul_comm z,mul_comm z]
    exact fun e => h (m.disc.mul_reflect (ne_of_gt c) e)

instance (m : Engine) : CanonicallyOrderedAdd m.X where
  le_self_add _ x := (m.disc.le_iff _ _).mpr ⟨x,rfl⟩
  exists_add_of_le h := by
    obtain ⟨d,hd⟩ := (m.disc.le_iff _ _).mp h
    exact ⟨d,hd.symm⟩

variable {m : Engine} {x y z : m.X}

theorem nn (x : m.X) : 0 ≤ x := m.disc.least _

theorem step (h : x < y) : x+1 ≤ y := m.disc.discrete h

theorem step_iff : x+1 ≤ y ↔ x < y :=
  ⟨fun h => lt_of_lt_of_le (lt_add_one x) h,step⟩

theorem pos_iff : 0 < y ↔ 1 ≤ y := by
  simpa using (step_iff (x := (0:m.X)) (y := y)).symm

theorem next_iff : x < y+1 ↔ x ≤ y := by
  rw [← step_iff,add_le_add_iff_right]

theorem diff (h : x ≤ y) : ∃ z, x+z=y := (m.disc.le_iff _ _).mp h

theorem pred (h : 0 < x) : ∃ z, z+1=x := m.disc.predecessor h.ne'

def Upper (m : Engine) := m.R.Models 0

def ofSharp (m : Sharp.World) : Engine :=
  ⟨_,m.O,m.h.toBasic,Blocks.polynomial_of_successor m.h⟩

end
end Engine
end Rank

