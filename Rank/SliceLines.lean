import Rank.ReplayAll
import Rank.CopyBack
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Disjoint long lines in an arbitrary model

The printed word is a model element. We form an external list only after
proving a standard bound for the cardinality of every finite subset of
the positions in question. Distinct occurrences with the same spelling
are charged separately.
-/

namespace Rank.Print

open Rank.Engine Rank.Warp
noncomputable section
variable {m : Engine} {h : m.Upper} {s t : m.X} {w : Text h}

namespace Slice

abbrev Entry (h : m.Upper) := m.X × Text h

/-- Finite subsets of the lines have disjoint spelling intervals. This
also puts any such finite subset into strict chronological order. -/
theorem ordered (F : Finset (Entry h)) (n : m.X)
    (a : ∀ p ∈ F, Written w p.1 p.2 ∧ p.1 ≤ n) :
    (∑ p ∈ F, size p.2) ≤ n ∧
    ∃ ys : List (Entry h), ys.length = F.card ∧
      (∀ p, p ∈ ys ↔ p ∈ F) ∧ ys.Pairwise (fun p q => p.1 < q.1) := by
  classical
  induction F using Finset.strongInductionOn generalizing n with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl|b
    · exact ⟨by simp,[],by simp⟩
    obtain ⟨⟨j,x⟩,hj,e⟩ := F.exists_max_image Prod.fst b
    have H := a (j,x) hj
    change Written w j x ∧ j ≤ n at H
    obtain ⟨c,r⟩ := H
    have less : ∀ p ∈ F.erase (j,x), p.1 < j := by
      intro p hp
      obtain ⟨ne,u⟩ := Finset.mem_erase.mp hp
      refine lt_of_le_of_ne (e p u) fun eq => ne (Prod.ext eq ?_)
      exact (a p u).1.unique (eq.symm ▸ c)
    obtain ⟨d,y,rfl,z⟩ := c
    have l : ∀ p ∈ F.erase (d.stop+1,x), Written w p.1 p.2 ∧ p.1 ≤ d.start := by
      intro p hp
      have g := (a p (Finset.mem_of_mem_erase hp)).1
      exact ⟨g,y.right_of g.beg (next_iff.mp (less p hp))⟩
    obtain ⟨u,ys,v,q,pair⟩ := ih _ (Finset.erase_ssubset hj) d.start l
    constructor
    · rw [← F.sum_erase_add (fun p => size p.2) hj]
      exact (add_le_add_right u _).trans
        (z.end_eq.le.trans (le_self_add.trans r))
    refine ⟨ys ++ [(d.stop+1,x)],?_,?_,?_⟩
    · simpa [v] using Finset.card_erase_add_one hj
    · intro p
      simp only [List.mem_append,q,List.mem_singleton,Finset.mem_erase]
      by_cases g : p = (d.stop+1,x)
      · simp [g,hj]
      · simp [g]
    rw [List.pairwise_append]
    refine ⟨pair,by simp,?_⟩
    intro p hp y hy
    rw [List.mem_singleton.mp hy]
    exact less _ ((q p).mp hp)

private theorem listable {α : Type} (P : α → Prop) (b : ℕ)
    (bound : ∀ F : Finset α, (∀ x ∈ F, P x) → F.card < b) :
    ∃ F : Finset α, ∀ x, x ∈ F ↔ P x := by
  classical
  by_contra fail
  have grow (n : ℕ) : ∃ F : Finset α, (∀ x ∈ F, P x) ∧ F.card = n := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨F,u,v⟩ := ih
      have more : ∃ x, P x ∧ x ∉ F := by
        by_contra bad
        exact fail ⟨F,fun x => ⟨u x,fun p => by_contra fun q => bad ⟨x,p,q⟩⟩⟩
      obtain ⟨x,p,q⟩ := more
      refine ⟨insert x F,?_,by simp [q,v]⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|r
      · exact p
      exact u y r
  obtain ⟨F,u,v⟩ := grow b
  exact (bound F u).ne v

/-- If the word fits in a standard multiple of the threshold then
there are externally only finitely many longer lines. -/
theorem finite (C : ℕ) (bound : size w < (C:m.X)*t) :
    ∃ F : Finset (Entry h), ∀ p, p ∈ F ↔ t < size p.2 ∧ Written w p.1 p.2 := by
  refine listable _ C ?_
  intro F a
  have cost := (ordered (w := w) F (size w) (fun p hp =>
    ⟨(a p hp).2,(a p hp).2.bound⟩)).1
  have b : (F.card:m.X)*t ≤ size w := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact (Finset.sum_le_sum (fun p hp => (a p hp).1.le)).trans cost
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right (b.trans_lt bound) (nn t))

end Slice
end
end Rank.Print
