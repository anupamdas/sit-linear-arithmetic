import SIT.FragU
import SIT.FragDefBinary

/-!
# Extraction of a single bounded formula with two free variables

The same two input slots and the same formula work simultaneously in
all functional models, including all nonstandard inputs. Only slots
0 and 1 may occur free, as checked by the syntactic scope test.
-/
namespace SIT.FragU
open FragBuss FragTable Semantics

def twoInputs : Ctx where
  X m := m.D × m.D
  next := 2
  sat _ σ v := σ 0 = v.1 ∧ σ 1 = v.2
  stable := by
    intro m σ v h i hi d
    exact ⟨(set_other (by omega : 0 ≠ i) _ _).trans h.1,
      (set_other (by omega : 1 ≠ i) _ _).trans h.2⟩

theorem firstInput : Num twoInputs (fun _ => Prod.fst) :=
  ⟨.var 0,by intro j hj; change 2 ≤ j at hj; simp [Term.omits,show j ≠ 0 by omega],
    fun _ _ _ h => h.1⟩

theorem secondInput : Num twoInputs (fun _ => Prod.snd) :=
  ⟨.var 1,by intro j hj; change 2 ≤ j at hj; simp [Term.omits,show j ≠ 1 by omega],
    fun _ _ _ h => h.2⟩

theorem binary (P : ∀ m : Model, m.D → m.D → Prop)
    (h : Pred twoInputs (fun m x => P m x.1 x.2)) :
    ∃ a : Formula, a.bounded = true ∧ ∀ m, DefinesTwo m.O (P m) a := by
  obtain ⟨a,ha,g⟩ := h
  refine ⟨a.trim twoSlots, Formula.trim_bounded _ ha, ?_⟩
  intro m
  refine ⟨Formula.trim_inScope _ _,?_⟩
  intro σ
  rw [m.O.sat_trim]
  exact g m _ (σ 0,σ 1) ⟨rfl,rfl⟩

end SIT.FragU
