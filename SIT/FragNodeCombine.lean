import SIT.FragNodeCertify
import SIT.FragCalcAtomRows
import SIT.FragCheckNegGives
import SIT.FragNodeBdEmit

/-!
# Combining marked constructors for the certificate pass

The grammar decomposition is applied to the source word in the model.
The finite variable sets and rates are chosen before the model, the
table prefix, the input proof and the individual request.
-/
namespace SIT.FragNode.Pass
open FragBuss FragTable FragScan FragScan.Grammar FragPositive FragCheck FragLengthGraph Words
noncomputable section

variable {i : Nat}

def ProduceAll (i C : Nat) (W : List Nat) (d : Nat) (m : Model) (n : m.D) (p : m.R.Word) :=
  ∀ (t q x a b : m.R.Word), m.stream.checked (row W d m n p) t →
    invariant i t q → x.isName → tallies.form m a →
    GuardMark.marked lengthF p n d (m.R.word [.all] ⋄ x ⋄ a) →
    (layout W).node (Names.graph W m) t (m.R.word [.all] ⋄ x ⋄ a) b →
    ∀ r ∈ requests i, needed i (m.R.word [.all] ⋄ x ⋄ a) r →
      Gives i C q (m.R.word [.all] ⋄ x ⋄ a) b r

private theorem classes {u : Tok} (h : u ∈ formTags) :
    u ∈ Atomic.tags ∨ u = .neg ∨ (u = .imp ∨ u = .iff) ∨ u = .all ∨ u = .bd := by
  cases u <;> simp [formTags] at h <;> decide

set_option maxHeartbeats 1200000 in
theorem combine (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E, ∀ C, ∀ {D : Type} {R : Ops D} (H : R.Models i) (d : Nat) (n : D)
        (p : H.ring.Word), ProduceAll i C W d (words H hi) n p →
          Produce i (E + C) W d (words H hi) n p := by
  obtain ⟨xs,atRate⟩ := Atomic.atomic_rows hi
  obtain ⟨ys,negRate⟩ := Negation.budget hi
  obtain ⟨zs,biRate⟩ := Binary.budget hi
  obtain ⟨us,bdRate⟩ := produce_bd hi
  refine ⟨(xs ++ ys) ++ (zs ++ us),?_⟩
  intro W hW cover
  obtain ⟨A,atom⟩ := atRate W hW (fun j hj => cover j (by simp [hj]))
  obtain ⟨N,neg⟩ := negRate W hW (fun j hj => cover j (by simp [hj]))
  obtain ⟨B,bin⟩ := biRate W hW (fun j hj => cover j (by simp [hj]))
  obtain ⟨D₀,bd⟩ := bdRate W hW (fun j hj => cover j (by simp [hj]))
  refine ⟨A + N + B + D₀,?_⟩
  intro C D R H d n p all t q a b ht inv hf mark node r hr need
  obtain ⟨u,hu,v,rfl,args⟩ := hf.out
  rcases classes hu with ha | rfl | hbi | rfl | rfl
  · have out := atom (H := H) ha hr node need inv.1
    unfold Gives labels
    rw [FragU.Checker.labels_eq H hi FragU.cleanLength (length_meaning H hi)]
    exact out.raise (by omega)
  · exact (Negation.produce (H := H) neg ht inv node r hr need).raise (by omega)
  · have slots' : slots u = [true,true] := by rcases hbi with rfl|rfl <;> rfl
    rw [slots'] at args
    obtain ⟨x,y,rfl,hx,_⟩ := args
    exact (Binary.produce (H := H) bin ht inv hbi hx node r hr need).raise (by omega)
  · obtain ⟨x,_,rfl,hx,y,_,rfl,hy,rfl⟩ := args
    rw [rightId] at mark node need ⊢
    exact (all t q x y b ht inv hx hy mark node r hr need).raise (by omega)
  · obtain ⟨x,_,rfl,hx,y,_,rfl,hy,z,_,rfl,hz,rfl⟩ := args
    rw [rightId] at node need ⊢
    exact (bd H ht inv hx hy hz node r hr need).raise (by omega)

end
end SIT.FragNode.Pass
