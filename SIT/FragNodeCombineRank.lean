import SIT.FragNodeCombine
import SIT.FragModalAllGives

/-!
# Restricting the remaining requests to rank and matrix at an unbounded binder

For these two requests the recognition of guarded binders matters.
The ordinary formation, bounded-variable checks, and absence requests
at the same binder already admit the required ordinary proof blocks.
-/
namespace SIT.FragNode.Pass
open FragBuss FragTable FragScan FragScan.Grammar FragPositive FragCheck FragLengthGraph
noncomputable section

variable {i : Nat}

def ProduceAllRank (i C : Nat) (W : List Nat) (d : Nat) (m : Model) (n : m.D) (p : m.R.Word) :=
  ∀ (t q x a b : m.R.Word), m.stream.checked (row W d m n p) t →
    invariant i t q → x.isName → tallies.form m a →
    GuardMark.marked lengthF p n d (m.R.word [.all] ⋄ x ⋄ a) →
    (layout W).node (Names.graph W m) t (m.R.word [.all] ⋄ x ⋄ a) b →
    ∀ r ∈ requests i, (r = .matrix ∨ ∃ j v, r = .sign j v) →
      needed i (m.R.word [.all] ⋄ x ⋄ a) r → Gives i C q (m.R.word [.all] ⋄ x ⋄ a) b r

theorem combineRank (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E, ∀ C, ∀ {D : Type} {R : Ops D} (H : R.Models i) (d : Nat) (n : D)
        (p : H.ring.Word), ProduceAllRank i C W d (words H hi) n p →
          Produce i (E + C) W d (words H hi) n p := by
  obtain ⟨xs,others⟩ := combine hi
  obtain ⟨ys,quant⟩ := Quantifier.budget hi
  refine ⟨xs ++ ys,?_⟩
  intro W hw cover
  obtain ⟨A,rest⟩ := others W hw (fun j hj => cover j (List.mem_append_left _ hj))
  obtain ⟨B,rate⟩ := quant W hw (fun j hj => cover j (List.mem_append_right _ hj))
  refine ⟨A+B,?_⟩
  intro C D R H d n p ranks
  rw [Nat.add_assoc]
  apply rest
  intro t q x a b ht inv hx hf mark node r hr need
  by_cases h : r = .form ∨ r = .well ∨ r = .absent
  · exact (Quantifier.produce (H := H) rate ht inv hx hf node r h need).raise (Nat.le_add_right _ _)
  · have g : r = .matrix ∨ ∃ j v, r = .sign j v := by cases r <;> simp_all
    exact (ranks t q x a b ht inv hx hf mark node r hr g need).raise (Nat.le_add_left _ _)

end
end SIT.FragNode.Pass
