import SIT.GenTable
import SIT.NameInternal

/-! # Generalization on ordinary proof words

The internal name proof and the generalization block have a common
finite set of required prefix variables, independent of the input.
-/
namespace SIT.AuxGen

theorem complete :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ i ∈ xs, i ≠ 0 → i ∈ W) → ∃ E, Case W E := by
  obtain ⟨xs,h⟩ := of_names
  obtain ⟨ys,g⟩ := NameTemplates.library
  refine ⟨xs ++ ys,?_⟩
  intro W hW hw
  have lib := g W hW (fun i hi => hw i (List.mem_append_right _ hi))
  obtain ⟨D,hd⟩ := NameTemplates.certificates hW lib
  apply h W (fun i hi => hw i (List.mem_append_left _ hi)) D
  intro m n v x hx
  obtain ⟨z,hz⟩ := NameTemplates.flag_exists v
  exact ⟨z,hd hx hz⟩

end SIT.AuxGen
