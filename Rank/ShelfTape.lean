import Rank.ShelfStd
import Rank.ShelfBounds

/-! A standard tape with pair-valued rows. Unused rows repeat one entry. -/

namespace Rank.Gap.Check
open SIT Engine Shelf

private theorem cells {w : ℕ} (f : ℕ → ℕ) (g : ∀ i, Shelf.width (f i) ≤ w) (n : ℕ) :
    ∃ z : ℕ, Shelf.width z ≤ n*w ∧ ∀ i : ℕ, i < n → Slice (m := std) z (i*w : ℕ) w (f i) := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨z,h,b⟩ := ih
    obtain ⟨u,t,q,v⟩ := glue_end (m := std) (t := z) (v := f n) (w := w)
      (short (m := std) (n*w : ℕ)) h (g n)
    refine ⟨u,by rw [Nat.succ_mul]; exact t,?_⟩
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|e
    · exact v
    have d : i*w + w ≤ n*w := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right w e
    apply (q.move _).mp
    · exact b i e
    · exact d

private theorem paired {n w : ℕ} (g : ℕ → ℕ × ℕ)
    (h : ∀ i, Shelf.width (g i).1 ≤ w ∧ Shelf.width (g i).2 ≤ w) :
    ∃ z : ℕ, Shelf.width z ≤ (n+n+2)*w ∧
       ∀ i : ℕ, i ≤ n →
        key (m := std) w z i = (g i).2 ∧ flagAt (m := std) w z i = (g i).1 := by
  let f := fun i : ℕ => if i%2 = 0 then (g (i/2)).2 else (g (i/2)).1
  have b : ∀ i, Shelf.width (f i) ≤ w := by
    intro i
    unfold f
    split
    · exact (h _).2
    · exact (h _).1
  obtain ⟨z,t,a⟩ := cells f b (n+n+2)
  have read (i : ℕ) (e : i < n+n+2) :
      entry (m := std) z w i = f i :=
    (field_slice (m := std) z (i*w : ℕ) w).unique (a i e)
  refine ⟨z,t,fun i e => ?_⟩
  change entry (m := std) z w (i+i : ℕ) = _ ∧ entry (m := std) z w (i+i+1 : ℕ) = _
  rw [read _ (by omega),read _ (by omega)]
  simp [f,show (i+i)%2 = 0 by omega,show (i+i+1)%2 ≠ 0 by omega,
    show (i+i)/2 = i by omega,show (i+i+1)/2 = i by omega]

theorem pack_tape {n w : ℕ} (xs : List (ℕ × ℕ)) (a : xs.length ≤ n+1)
    (b : xs ≠ []) (h : ∀ l x, (l,x) ∈ xs → Shelf.width l ≤ w ∧ Shelf.width x ≤ w) :
    ∃ z : ℕ, Shelf.width z ≤ (n+n+2)*w ∧ ∀ x l : ℕ,
      (∃ i : std.X, i ≤ n ∧ key (m := std) w z i = x ∧ flagAt (m := std) w z i = l) ↔
      (l,x) ∈ xs := by
  have d : 0 < xs.length := List.length_pos_iff.mpr b
  let g : ℕ → ℕ × ℕ := fun i => if e : i < xs.length then xs[i] else xs[0]
  have gm (i : ℕ) : g i ∈ xs := by
    unfold g
    split <;> exact List.getElem_mem ..
  have hw (i : ℕ) := h (g i).1 (g i).2 (gm i)
  obtain ⟨z,t,q⟩ := paired (n := n) g hw
  refine ⟨z,t,?_⟩
  intro x l
  constructor
  · rintro ⟨i,u,rfl,rfl⟩
    obtain ⟨c,e⟩ := q i u
    rw [c,e]
    exact gm i
  · intro l
    obtain ⟨i,u,eq⟩ := List.mem_iff_getElem.mp l
    have p : i ≤ n := by omega
    obtain ⟨c,e⟩ := q i p
    have t : g i = _ := (dif_pos u).trans eq
    rw [t] at c e
    exact ⟨i,p,c,e⟩

end Rank.Gap.Check
