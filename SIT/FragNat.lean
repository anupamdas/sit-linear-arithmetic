import SIT.FragPresentation
import SIT.FragLengthGraph
import SIT.FragCheck

/-!
# The standard model of the positive fragments

The arithmetic operations are ordinary natural number operations.
General induction on naturals is used only for this standard model.
For each index, the relational presentation with the explicit length
graph is sound, hence consistent, in the external metatheory.
-/
namespace SIT.FragBuss

def standard : Ops Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  le := Nat.le
  len n := if n = 0 then 0 else n.log2 + 1
  half n := n / 2
  msp x y := x / 2^y

theorem standard_discrete : standard.Discrete where
  add_zero := Nat.add_zero
  mul_zero := Nat.mul_zero
  mul_one := Nat.mul_one
  add_comm := Nat.add_comm
  mul_comm := Nat.mul_comm
  add_assoc := Nat.add_assoc
  mul_assoc := Nat.mul_assoc
  mul_add := Nat.mul_add
  add_cancel := Nat.add_right_cancel
  one_ne_zero := Nat.one_ne_zero
  le_iff x y := by
    change x ≤ y ↔ ∃ z, x + z = y
    exact ⟨fun h => ⟨y-x,by omega⟩,by rintro ⟨z,rfl⟩; omega⟩
  antisymm := Nat.le_antisymm
  total := Nat.le_total
  one_le := Nat.pos_of_ne_zero

theorem standard_length_cut (x y : Nat) : standard.len x ≤ y ↔ x < 2^y := by
  by_cases z : x = 0
  · subst x
    exact iff_of_true (Nat.zero_le _) (Nat.two_pow_pos _)
  change (if x = 0 then 0 else x.log2+1) ≤ y ↔ _
  rw [if_neg z]
  exact Nat.log2_lt z

theorem standard_jump (y u : Nat) :
    standard.len u = y ∧ standard.len (u+1) = y+1 ↔ u+1 = 2^y := by
  constructor
  · rintro ⟨l,h⟩
    have a := (standard_length_cut u y).mp (Nat.le_of_eq l)
    have b : ¬ u+1 < 2^y := fun e => Nat.not_succ_le_self y
      (h ▸ (standard_length_cut (u+1) y).mpr e : y+1 ≤ y)
    omega
  intro e
  have h : standard.len (2^y) = y+1 := by
    change (if 2^y = 0 then 0 else (2^y).log2+1) = _
    rw [if_neg (Nat.ne_of_gt (Nat.two_pow_pos _)),Nat.log2_two_pow]
  refine ⟨Nat.le_antisymm ((standard_length_cut u y).mpr (by omega)) ?_, e.symm ▸ h⟩
  cases y with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [Nat.pow_succ] at e
    have a := Nat.two_pow_pos j
    have b : ¬ standard.len u ≤ j := fun l => by
      have z := (standard_length_cut u j).mp l
      omega
    omega

theorem standard_msp : standard.ShiftLaw := by
  intro x y q
  change ((∃ n, standard.len x = n ∧ n ≤ y) ∧ q = 0 ∨
    ∃ u, u+1 ≤ x ∧ standard.len u = y ∧ standard.len (u+1) = y+1 ∧
      q*(u+1) ≤ x ∧ ¬(q+1)*(u+1) ≤ x) ↔ x / 2^y = q
  constructor
  · rintro (⟨⟨n,rfl,le⟩,rfl⟩|⟨u,_,l,h,lo,hi⟩)
    · exact Nat.div_eq_of_lt ((standard_length_cut ..).mp le)
    · rw [← (standard_jump y u).mp ⟨l,h⟩]
      exact Nat.div_eq_of_lt_le lo (Nat.lt_of_not_ge hi)
  rintro rfl
  by_cases lt : x < 2^y
  · exact .inl ⟨⟨_,rfl,(standard_length_cut ..).mpr lt⟩,Nat.div_eq_of_lt lt⟩
  have pos := Nat.two_pow_pos y
  obtain ⟨u,e⟩ : ∃ u, u+1 = 2^y := ⟨2^y-1,by omega⟩
  obtain ⟨l,h⟩ := (standard_jump y u).mpr e
  refine .inr ⟨u,by omega,l,h,?_,?_⟩
  · rw [e]
    exact (Nat.le_div_iff_mul_le pos).mp (Nat.le_refl _)
  · rw [e]
    exact Nat.not_le.mpr ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))

theorem standard_basic : standard.Basic where
  msp_iff := standard_msp
  discrete := standard_discrete
  half_iff x y := by
    change x = y / 2 ↔ x + x = y ∨ x + x + 1 = y
    omega
  len_zero := by decide
  len_one := by change Nat.log2 1 + 1 = 1; rw [Nat.log2,if_neg (by decide)]
  len_even x hx := by
    change x ≠ 0 at hx
    change standard.len (x+x) = standard.len x + 1
    simp only [standard,if_neg hx,if_neg (show x+x ≠ 0 by omega)]
    rw [Nat.log2,if_pos (show x+x ≥ 2 by omega),show (x+x)/2 = x by omega]
  len_odd x := by
    change standard.len (x+x+1) = standard.len x + 1
    by_cases hx : x = 0
    · subst x; change Nat.log2 1 + 1 = 1; rw [Nat.log2,if_neg (by decide)]
    simp only [standard,if_neg hx,if_neg (show x+x+1 ≠ 0 by omega)]
    rw [Nat.log2,if_pos (show x+x+1 ≥ 2 by omega),show (x+x+1)/2 = x by omega]
  len_mono := by
    intro x y h
    change x ≤ y at h
    change standard.len x ≤ standard.len y
    by_cases hx : x = 0
    · subst x; exact Nat.zero_le _
    have hy : y ≠ 0 := by omega
    simp only [standard,if_neg hx,if_neg hy]
    exact Nat.add_le_add_right ((Nat.le_log2 hy).mpr (Nat.le_trans (Nat.log2_self_le hx) h)) _

theorem standard_models (i : Nat) : standard.Models i where
  toBasic := standard_basic
  ind := by
    intro _ _ _ _ start step n
    induction n with
    | zero => exact start
    | succ n ih => exact step n ih

end SIT.FragBuss

namespace SIT.FragPresentation
open FragBuss FragLengthGraph
variable {L : Fm} {i : Nat}

theorem standard_sound (hw : L.WF) (hl : Means standard L) {A : Fm}
    (d : (theory L hw i).Proves A) : standard.graphs.Valid A :=
  FragCalc.sound (models_extension _ standard_basic hl) (sound (standard_models i) hl) d

theorem consistent (hw : L.WF) (hl : Means standard L) (i : Nat) :
    ¬ (theory L hw i).Proves Form.bot := by
  intro h
  exact standard_sound hw hl h (fun _ => 0) (fun _ => rfl)

theorem standard_length : Means standard lengthF :=
  length_sat (standard_models 1) (Nat.le_refl _)

theorem length_consistent (i : Nat) :
    ¬ (theory lengthF length_wf i).Proves Form.bot :=
  consistent length_wf standard_length i

theorem length_no_proof (i p : Nat) :
    FragCheck.checkCode (admits lengthF i) (extension lengthF) p (Words.code Form.bot) = false := by
  cases e : FragCheck.checkCode (admits lengthF i) (extension lengthF) p (Words.code Form.bot) with
  | false => rfl
  | true => exact (length_consistent i (FragCheck.provable_iff_code.mpr ⟨p,e⟩)).elim

end SIT.FragPresentation
