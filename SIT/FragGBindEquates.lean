import SIT.FragGBindBlocks
import SIT.FragGBindLiteral
import SIT.FragGBindSides

/-! # Uniform proof budget for all equations in any instruction guard -/
namespace SIT.FragNode.GBind
open Words FragLengthGraph FragScan FragBuss FragPositive
open FragNode.Names (hp bundle isActive)
noncomputable section

variable {i : Nat} {W : List Nat} {E : Nat}

theorem Tree.used_iff {j : Nat} {u : Tree} : Tree.input j ∈ u.nodes ↔ j ∈ u.used := by
  induction u with
  | input | lit | fixed => simp [nodes,used]
  | one _ _ ih => simp [nodes,used,ih]
  | two _ _ _ ih ig => simp [nodes,used,ih,ig]
  | three _ _ _ _ ih ig ik => simp [nodes,used,ih,ig,ik]

theorem equates_input {hi : 1 ≤ i} (active : Names.ActiveProof hi W E) (j : Nat) :
    Equates hi W E (.input j) := by
  intro D R H t a q u ρ z f valid rd b ap hs
  have hj := Tree.used_iff.mp hs
  unfold Block
  rw [equation,print_cert ap]
  exact active (H := H) (rd.input j hj) (valid.active hj)
    (input_le hi (a := a) j (.inl hj))

theorem equates_lit (hi : 1 ≤ i) (hw : 0 ∉ W) (j : Nat) : ∃ E, Equates hi W E (.lit j) := by
  obtain ⟨E,h⟩ := literal_rate hi W (key (.lit j)) (describes_ref hw j)
  refine ⟨E,?_⟩
  intro D R H t a q u ρ z f _ rd b ap hs
  have e : z (key (.lit j)) = H.ring.word (word (ref W j)) :=
    Names.graph_standard (m := words H hi) (W := W) (j := j) (rd.nodes _ hs)
  exact h H (a := b) (q := q) (f := f) ((ap.eq _).trans e)

theorem equates_fixed (hi : 1 ≤ i) (hw : 0 ∉ W) (B : Fm) : ∃ E, Equates hi W E (.fixed B) := by
  obtain ⟨E,h⟩ := literal_rate hi W (key (.fixed B)) (desc_word hw B)
  refine ⟨E,?_⟩
  intro D R H t a q u ρ z f _ rd b ap hs
  have e : z (key (.fixed B)) = H.ring.word (word (desc W B)) := rd.nodes _ hs
  exact h H (a := b) (q := q) (f := f) ((ap.eq _).trans e)

theorem equations (hi : 1 ≤ i) (hw : 0 ∉ W) (active : Names.ActiveProof hi W E) :
    ∃ K, ∀ u ∈ patterns, ∀ s ∈ u.nodes, Equates hi W K s := by
  have each (s : Tree) : ∃ K, Equates hi W K s := by
    cases s with
    | input j => exact ⟨E,equates_input active j⟩
    | lit j => exact equates_lit hi hw j
    | fixed B => exact equates_fixed hi hw B
    | _ => exact composite_cost hi W _ trivial
  have cover (l : List Tree) : ∃ K, ∀ s ∈ l, Equates hi W K s := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons s l ih =>
      obtain ⟨B,f⟩ := each s
      obtain ⟨C,g⟩ := ih
      refine ⟨max B C,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · exact f.raise (Nat.le_max_left ..)
      · exact Equates.raise (g _ hv) (Nat.le_max_right ..)
  obtain ⟨K,h⟩ := cover (patterns.flatMap Tree.nodes)
  exact ⟨K,fun u hu s hs => h s (List.mem_flatMap.mpr ⟨u,hu,hs⟩)⟩

end
end SIT.FragNode.GBind
