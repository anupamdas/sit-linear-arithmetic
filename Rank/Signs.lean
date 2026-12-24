import Rank.BothForms

/-!
# Producing the two polarity planes for all positive levels
-/

namespace Rank.Positive

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Rank.Print
open scoped SIT.Sharp
open SIT.FragLengthGraph (lengthF)
noncomputable section
variable {M : FragTable.Model} {w x y z a b t : X M} {i k : ℕ} {e : Bool} {Γ : Ctx M.D}


open Sharp.MatrixScan (WellBounds)

def pass (x : X M) (e : Bool) (k : ℕ) :=
  WellBounds x ∧ FragCheck.Guarded.holds M lengthF k e x

theorem positive_bits {j v : M.D} (d : M.h.lenOps.Jump j v) (t : M.D) :
    Sharp.Bit M.O t j ↔ FragMask.bit M.h t j :=
  (Sharp.mark_bit (H M) d).symm.trans (FragLengthGraph.Mark.bit_iff d)

theorem bit_iff (j t : M.D) (l : M.O.le j (M.O.len t)) :
    Sharp.Bit M.O t j ↔ FragMask.bit M.h t j := by
  obtain ⟨v,_,d,_⟩ := M.h.bit_power l
  exact positive_bits (M := M) d t

theorem scan_sign {w : WFn M.h Γ} {j : Fn Γ}
    (a : WNum M.h Γ w) (v : Num M.O Γ j) (e : Bool) (k : ℕ) :
    Both M.O Γ (fun y => ∃ x : X M, Sharp.Slice (m := W (H M)) (w y) (j y) x ∧
      Formed x ∧ pass x e k) := by
  refine (a.subword (Nat.le_refl 1) (G := fun y l x _ =>
    M.h.size l = j y ∧ (FragCheck.Fold.parser M).form x ∧
      FragMatrixScan.WellBounds (m := M) x ∧ FragCheck.Guarded.holds M lengthF k e x)
    ?_).congr ?_
  · intro Δ _ b l x u p q _
    exact (p.size.eq (v.lift b)).and (((FragCheck.Fold.parser M).test q).and
      ((FragMatrixScan.well_bounds_def M q).and (FragCheck.Guarded.holds_def M lengthF k e q)))
  intro y
  constructor
  · rintro ⟨l,x,r,f,d,g,u⟩
    exact ⟨x,⟨l,r,f.trans (Sharp.assoc (m := W (H M)) ..),d⟩,
      (form_iff (M := M) x).mpr g,u⟩
  · rintro ⟨x,⟨l,r,f,d⟩,g,u⟩
    exact ⟨l,x,r,f.trans (Sharp.assoc ..).symm,d,(form_iff x).mp g,u⟩

theorem signs (w : X M) (e : Bool) (k : ℕ) :
    ∃ t, M.O.le (M.O.len t) (size w) ∧ ∀ j, ¬M.O.le (size w) j → (Sharp.Bit M.O t j ↔
      ∃ x, Sharp.Slice w j x ∧ Formed x ∧ pass x e k) := by
  obtain ⟨v,_,power,_⟩ := M.h.bit_power (M.h.size_bound (Nat.le_refl 1) w)
  apply Ctx.withWord (H := M.h) (Ctx.start M.O) w
  intro Γ r _ σ y hy hw
  have q := Ctx.addSat hy v
  obtain ⟨t,l,d⟩ := FragMask.comprehension M.h (Nat.le_refl 1) q (Num.param Γ M.O v)
    (P := fun _ j => ∃ x, Sharp.Slice w j x ∧ Formed x ∧ pass x e k)
    (fun {_ _} b {_} hj => scan_sign (M := M) (hw.lift ((Γ.addExt v).comp b)) hj e k) power
  refine ⟨t,(power.boundary _).mp l,?_⟩
  intro i p
  obtain ⟨v,_,z,_⟩ := M.h.bit_power (M.R.trans (M.R.le_of_lt p) (width_le w))
  exact (positive_bits (M := M) z t).trans (d _ p)


end
end Rank.Positive

