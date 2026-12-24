import Bound.Product

/-! # Transfer of the base axioms to the unrestricted ultraproduct -/

namespace SIT.Parikh
open Semantics FragBuss Rank.Ultra
noncomputable section

/-- The extra symbols, when used, are bounded by their main argument. -/
structure SmallOps {D : Type} (R : Ops D) : Prop where
  disc : R.Discrete
  len : ∀ x, R.le (R.len x) x
  half : ∀ x, R.le (R.half x) x
  msp : ∀ x y, R.le (R.msp x y) x

theorem smallOfPind {D : Type} {R : Ops D} (h : R.Basic) (e : Blocks.PInduction R) :
    SmallOps R :=
  ⟨h.discrete,Blocks.Weak.len_le h e,Blocks.Weak.half_bound h,Blocks.Weak.msp_le h⟩

namespace Family
variable (F : Family)

theorem discrete (h : ∀ i, (F.ops i).Discrete) : F.prod.Discrete where
  add_zero := by
    rw [F.forall_seq]
    intro x
    rw [F.zero,F.add,el_eq]
    exact Often.all (fun i => (h i).add_zero _)
  mul_zero := by
    rw [F.forall_seq]
    intro x
    rw [F.zero,F.mul,el_eq]
    exact Often.all (fun i => (h i).mul_zero _)
  mul_one := by
    rw [F.forall_seq]
    intro x
    rw [F.one,F.mul,el_eq]
    exact Often.all (fun i => (h i).mul_one _)
  add_comm := by
    simp only [F.forall_seq,F.add,el_eq]
    exact fun _ _ => Often.all (fun i => (h i).add_comm ..)
  mul_comm := by
    simp only [F.forall_seq,F.mul,el_eq]
    exact fun _ _ => Often.all (fun i => (h i).mul_comm ..)
  add_assoc := by
    simp only [F.forall_seq,F.add,el_eq]
    exact fun _ _ _ => Often.all (fun i => (h i).add_assoc ..)
  mul_assoc := by
    simp only [F.forall_seq,F.mul,el_eq]
    exact fun _ _ _ => Often.all (fun i => (h i).mul_assoc ..)
  mul_add := by
    simp only [F.forall_seq,F.mul,F.add,el_eq]
    exact fun _ _ _ => Often.all (fun i => (h i).mul_add ..)
  add_cancel := by
    intro x y z
    rw [← el_rep x,← el_rep y,← el_rep z,F.add,F.add,el_eq,el_eq]
    exact fun w => w.mono fun i e => (h i).add_cancel e
  one_ne_zero := by
    rw [Ne,F.one,F.zero,el_eq,← Often.not_iff]
    exact Often.all (fun i => (h i).one_ne_zero)
  le_iff := by
    simp only [F.forall_seq,F.exists_seq,F.order,F.add,el_eq]
    intro f g
    rw [← F.often_ex (a := fun i z => (F.ops i).add (f i) z = g i)]
    exact Often.congr (Often.all fun i => (h i).le_iff ..)
  antisymm := by
    intro x y
    rw [← el_rep x,← el_rep y,F.order,F.order,el_eq]
    exact fun a b => (a.inter b).mono fun i e => (h i).antisymm e.1 e.2
  total := by
    simp only [F.forall_seq,F.order,← often_or]
    exact fun _ _ => Often.all (fun i => (h i).total ..)
  one_le := by
    intro x
    rw [← el_rep x,Ne,F.zero,F.one,F.order,el_eq,← Often.not_iff]
    exact fun a => a.mono fun i e => (h i).one_le e

theorem small (h : ∀ i, SmallOps (F.ops i)) : SmallOps F.prod where
  disc := F.discrete (fun i => (h i).disc)
  len := by
    simp only [F.forall_seq,F.len,F.order]
    exact fun _ => Often.all (fun i => (h i).len _)
  half := by
    simp only [F.forall_seq,F.half,F.order]
    exact fun _ => Often.all (fun i => (h i).half _)
  msp := by
    simp only [F.forall_seq,F.msp,F.order]
    exact fun _ _ => Often.all (fun i => (h i).msp ..)

theorem basic (h : ∀ i, (F.ops i).Basic) : F.prod.Basic where
  discrete := F.discrete (fun i => (h i).discrete)
  msp_iff := by
    unfold Ops.ShiftLaw
    simp only [F.forall_seq,F.msp,el_eq]
    intro x y q
    apply Iff.trans _ (Often.congr (Often.all fun i => (h i).msp_iff _ _ _))
    simp only [Ops.Shift,Ops.ShiftGraph,F.exists_seq,F.zero,F.len,F.succ,F.mul,
      F.order,el_eq,F.often_ex,often_or,often_and,Often.not_iff]
  half_iff := by
    simp only [F.forall_seq,F.half,F.add,F.succ,el_eq,← often_or]
    exact fun x y => Often.congr (Often.all fun i => (h i).half_iff ..)
  len_zero := by
    rw [F.zero,F.len,el_eq]
    exact Often.all (fun i => (h i).len_zero)
  len_one := by
    rw [F.one,F.len,el_eq]
    exact Often.all (fun i => (h i).len_one)
  len_even := by
    intro x
    rw [← el_rep x,Ne,F.zero,el_eq,← Often.not_iff,F.add,F.len,F.len,F.succ,el_eq]
    exact fun a => a.mono fun i e => (h i).len_even _ e
  len_odd := by
    simp only [F.forall_seq,F.add,F.succ,F.len,el_eq]
    exact fun _ => Often.all (fun i => (h i).len_odd _)
  len_mono := by
    intro x y
    rw [← el_rep x,← el_rep y,F.order,F.len,F.len,F.order]
    exact fun a => a.mono fun i e => (h i).len_mono e

end Family
end
end SIT.Parikh
