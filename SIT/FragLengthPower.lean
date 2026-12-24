import SIT.FragLength
import SIT.FragWordPower

/-!
# Length jumps coincide with the existing arithmetic power test

Each argument uses explicitly delimited induction. The first instance
descends from a given length jump, preserving a proposed odd divisor. The
second keeps track of the length of the product of a positive element by
the current power. Both have a bounded existential block over length and
arithmetic operations, with no power predicate inside the block.
-/

namespace SIT.FragLength
open Semantics

variable {D : Type} {M : Str D} {R : RingOps M}

/-- The displayed, individual instances below are discharged using Buss induction. -/
def Ind (R : RingOps M) (A : D → Prop) : Prop :=
  A (R.emb 0) → (∀ h, A h → A (R.addFn h (R.emb 1))) → ∀ h, A h

namespace Len
variable (L : Len R)

def Descent (p d j h : D) : Prop :=
  M.le h j → ∃ q, M.le q p ∧ ∃ r, M.le r p ∧ ∃ z, M.le z p ∧
    R.mulFn d r = q ∧ R.addFn z (R.emb 1) = q ∧
    L.len q = R.addFn (L.len z) (R.emb 1) ∧ R.addFn h (L.len z) = j

def Shift (p x j h : D) : Prop :=
  M.le h j → ∃ q, M.le q p ∧ ∃ z, M.le z p ∧
    R.addFn z (R.emb 1) = q ∧ L.len z = h ∧ L.len q = R.addFn h (R.emb 1) ∧
    L.len (R.mulFn x q) = R.addFn (L.len x) h

variable {L} {i j x y p q d : D}

theorem descent_iff (p d j h : D) : L.Descent p d j h ↔
    (M.le h j → ∃ q k, M.le q p ∧ L.Jump k q ∧ R.Dvd d q ∧ R.addFn h k = j) := by
  constructor
  · intro hs le
    obtain ⟨q,hq,r,_,z,_,eq,ez,hk,b⟩ := hs le
    exact ⟨q, L.len z, hq, ⟨⟨z,ez,rfl⟩,hk⟩, ⟨r,eq⟩,b⟩
  · intro hs le
    obtain ⟨q,hq,k'⟩ := hs le
    obtain ⟨l,w,⟨r,eq⟩,b⟩ := k'
    have hr := R.dvd_le ⟨_,(R.mul_comm r _).trans eq⟩ w.ne_zero
    obtain ⟨⟨z,zb,ez,ek⟩,wq⟩ := (L.jump_bounded _ _).mp w
    exact ⟨q,l,r,R.trans hr l,z,R.trans zb l,eq,ez,ek.symm ▸ wq,ek.symm ▸ b⟩

theorem shift_iff (p x j h : D) : L.Shift p x j h ↔
    (M.le h j → ∃ q, M.le q p ∧ L.Jump h q ∧ L.len (R.mulFn x q) = R.addFn (L.len x) h) := by
  constructor
  · intro hs le
    obtain ⟨q,hq,z,_,ez,e,w,t⟩ := hs le
    exact ⟨q,hq,⟨⟨z,ez,e⟩,w⟩,t⟩
  · intro hs le
    obtain ⟨q,hq,w,t⟩ := hs le
    obtain ⟨⟨z,zb,ez,e⟩,wq⟩ := (L.jump_bounded _ _).mp w
    exact ⟨q,hq,z,R.trans zb hq,ez,e,wq,t⟩

theorem Jump.pow (hp : L.Jump j p) (ind : FragWord.Weak M) (ho : L.Open)
    (desc : ∀ d, Ind R (L.Descent p d j)) : R.Pow p := by
  refine ⟨hp.ne_zero,?_⟩
  intro d hd
  by_cases even : R.Even d
  · exact Or.inr even
  left
  have run : L.Descent p d j j := by
    apply desc d
    · exact (descent_iff _ _ _ _).mpr fun _ => ⟨p,j,R.refl _,hp,hd,R.zero_add _⟩
    intro h ih
    apply (descent_iff _ _ _ _).mpr
    intro le
    obtain ⟨q,k,hq,qjump,⟨v,eq⟩,hk⟩ :=
      (descent_iff _ _ _ _).mp ih (R.trans (R.le_add_right _ _) le)
    have nk : k ≠ R.emb 0 := by
      intro ez
      rw [ez,R.add_zero] at hk
      exact R.lt_succ h (hk.symm ▸ le)
    obtain ⟨l,el⟩ := (R.le_iff _ _).mp ((R.one_le_iff k).mpr nk)
    rw [R.add_comm] at el
    subst k
    obtain ⟨w,hw,ew⟩ := qjump.halve ho
    have ewv : R.Even (R.mulFn d v) := ⟨w,ew.trans eq.symm⟩
    obtain ⟨u,eu⟩ := FragWord.even_of_even_mul R ind even ewv
    rw [← eu,← R.mul_assoc,R.mul_comm d (R.emb 2),R.mul_assoc,← ew] at eq
    have n2 : R.emb 2 ≠ R.emb 0 := fun z => absurd (R.inj z) (by decide)
    have sm := (hw.index_le qjump).mpr (R.le_add_right _ _)
    refine ⟨w,l,R.trans sm hq,hw,⟨u,R.mul_left_cancel n2 eq⟩,?_⟩
    rw [R.add_assoc,R.add_comm (R.emb 1),hk]
  obtain ⟨q,k,_,qjump,dq,bs⟩ := (descent_iff _ _ _ _).mp run (R.refl _)
  have e0 : k = R.emb 0 := R.add_left_cancel (bs.trans (R.add_zero _).symm)
  subst k
  rw [qjump.unique L.jump_zero] at dq
  exact (R.dvd_one_iff _).mp dq

theorem jump_of_pow (ho : L.Open) (ind : FragWord.Weak M)
    (desc : ∀ p d j, Ind R (L.Descent p d j)) (hp : R.Pow p) :
    ∃ j, L.Jump j p := by
  have nz : L.len p ≠ R.emb 0 := fun e => hp.1 ((L.zero_iff p).mp e)
  obtain ⟨j,ej⟩ := (R.le_iff _ _).mp ((R.one_le_iff _).mpr nz)
  rw [R.add_comm] at ej
  have bound : M.le j (L.len p) := ej ▸ R.le_add_right _ _
  obtain ⟨q,hq⟩ := L.jump_exists ho bound
  obtain ⟨l,u⟩ := hq.interval.mp ej.symm
  have sq := hq.pow ind ho (fun d => desc _ d _)
  obtain ⟨a,e⟩ := FragScale.pow_dvd R (ind _ FragScale.shape FragScale.fresh) sq hp l
  have st : R.LT a (R.emb 2) := by
    rw [← R.mul_lt_left _ _ q hq.ne_zero,e,R.mul_comm]
    exact u
  have sm : M.le a (R.emb 1) := (R.lt_succ_iff _ _).mp (by rw [R.add_emb]; exact st)
  have nz' := R.dvd_ne_zero (a := a) ⟨_,(R.mul_comm a q).trans e⟩ hp.1
  rw [R.antisymm sm ((R.one_le_iff _).mpr nz'),R.mul_one] at e
  exact ⟨j,e ▸ hq⟩

theorem Jump.shift (hp : L.Jump j p) (hx : x ≠ R.emb 0)
    (sh : Ind R (L.Shift p x j)) : L.len (R.mulFn x p) = R.addFn (L.len x) j := by
  have run : L.Shift p x j j := by
    apply sh
    · apply (shift_iff _ _ _ _).mpr
      intro _
      refine ⟨_,(R.one_le_iff _).mpr hp.ne_zero,L.jump_zero,?_⟩
      rw [R.mul_one,R.add_zero]
    intro h ih
    apply (shift_iff _ _ _ _).mpr
    intro le
    obtain ⟨q,_,hq,e⟩ := (shift_iff _ _ _ _).mp ih (R.trans (R.le_add_right _ _) le)
    refine ⟨_,(hq.double.index_le hp).mpr le,hq.double,?_⟩
    rw [← R.mul_assoc,R.mul_comm x (R.emb 2),R.mul_assoc,L.even _ (R.mul_ne_zero hx hq.ne_zero),
      e,R.add_assoc]
  obtain ⟨q,_,hq,e⟩ := (shift_iff _ _ _ _).mp run (R.refl _)
  rwa [hq.unique hp] at e

/-- Only multiplication of available powers is used. -/
theorem Jump.product (hp : L.Jump i p) (hq : L.Jump j q)
    (ind : FragWord.Weak M) (ho : L.Open) (desc : ∀ p d j, Ind R (L.Descent p d j))
    (sh : Ind R (L.Shift q p j)) : L.Jump (R.addFn i j) (R.mulFn p q) := by
  have pp := hp.pow ind ho (fun d => desc _ d _)
  have pq := hq.pow ind ho (fun d => desc _ d _)
  obtain ⟨k,hk⟩ := jump_of_pow ho ind desc (FragWord.pow_mul R ind pp pq)
  have e := hk.2.symm.trans (hq.shift hp.ne_zero sh)
  rw [hp.2,R.add_assoc,R.add_comm (R.emb 1),← R.add_assoc] at e
  rwa [← R.add_cancel e]

end Len
end SIT.FragLength
