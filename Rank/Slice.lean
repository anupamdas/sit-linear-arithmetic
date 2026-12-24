import Rank.SliceBudget

/-!
# An external finite list of all long proof lines

The cutoff is chosen from a standard number of scales, each by
dividing the nonstandard length parameter by a standard factor.
Only the *long* lines are listed. No list of the proof, or of its
short lines, appears in the argument.
-/

namespace Rank.Print

open Rank.Engine Rank.Warp
noncomputable section
variable {m : Engine} [Engine.Wide m] {h : m.Upper} {s : m.X} {w : Text h} {K : ℕ}

namespace Slice

theorem bottom (big : Large s) (hw : size w ≤ (K:m.X)*s) (n : ℕ) :
    ∃ t : m.X, Large t ∧ scale t n ≤ s ∧ ∃ C : ℕ, size w < (C:m.X)*t := by
  let d : ℕ := 2^n
  have pos : 0 < (d:m.X) := Nat.cast_pos.mpr (by unfold d; positivity)
  let t := quot s (d:m.X)
  obtain ⟨l,u⟩ := quot_bound s pos
  have g : Large t := by
    intro i
    by_contra v
    have e : t+1 ≤ ((i+1:ℕ):m.X) := by
      rw [Nat.cast_succ]; exact add_le_add_right (le_of_not_gt v) _
    have f := u.trans_le (mul_le_mul_of_nonneg_right e (nn _))
    rw [← Nat.cast_mul] at f
    exact (not_lt_of_ge (big ((i+1)*d)).le) f
  refine ⟨t,g,?_,(K+1)*2*d,?_⟩
  · simpa [scale,d,t] using l
  have sm : 0 < s := by simpa using big 0
  have tp : 0 < t := by simpa using g 0
  have v : t+1 ≤ 2*t := by rw [two_mul]; exact add_le_add_left (pos_iff.mp tp) _
  have f := u.trans_le (mul_le_mul_of_nonneg_right v (nn (d:m.X)))
  refine hw.trans_lt ((mul_lt_mul_of_pos_right (lt_add_one (K:m.X)) sm).trans_le ?_)
  refine (mul_le_mul_of_nonneg_left f.le (nn ((K:m.X)+1))).trans_eq ?_
  push_cast
  ring

omit [Engine.Wide m] in
theorem scale_lower (t : m.X) (j : ℕ) : t ≤ scale t j := by
  simpa [scale] using (mul_le_mul_of_nonneg_left
    (one_le_pow₀ (one_le_two : (1:m.X) ≤ 2) (n := j)) (nn t))

omit [Engine.Wide m] in
theorem scale_upper (t : m.X) {j n : ℕ} (a : j < n) :
    scale t j ≤ scale t n :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two a.le) (nn t)

end Slice

open Slice in
/-- The budget holds even when all duplicate occurrences are kept.
The list is in the order of the numerical endpoint of the printed line. -/
theorem slice_occurrences (big : Large s) (hw : size w ≤ (K:m.X)*s) (L : ℕ) :
    ∃ t : m.X, Large t ∧ t ≤ s ∧
    ∃ ys : List (Entry h), ys.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ i x, (i,x) ∈ ys ↔ t < size x ∧ Written w i x) ∧
      ((ys.length:m.X)+1)*(L:m.X)*t ≤ s := by
  let n := (2*K+1)*L+1
  obtain ⟨t,g,u,C,f⟩ := bottom big hw n
  obtain ⟨F,v⟩ := finite C f
  have b := (ordered (w := w) F (size w) (fun p hp =>
    ⟨((v p).mp hp).2,((v p).mp hp).2.bound⟩)).1
  obtain ⟨j,l,c⟩ := Slice.choose F L n (Nat.succ_pos _) (Nat.le_succ _) u (b.trans hw)
  have e (p : Entry h) :
      p ∈ above F (scale t j) ↔ scale t j < size p.2 ∧ Written w p.1 p.2 := by
    rw [above,Finset.mem_filter,v]
    exact ⟨fun q => ⟨q.2,q.1.2⟩,fun q => ⟨⟨(scale_lower t j).trans_lt q.1,q.2⟩,q.1⟩⟩
  obtain ⟨_,ys,y,r,a⟩ := ordered (w := w) (above F (scale t j)) (size w) (fun p hp =>
    ⟨((e p).mp hp).2,((e p).mp hp).2.bound⟩)
  exact ⟨scale t j,fun i => (g i).trans_le (scale_lower t j),(scale_upper t l).trans u,
    ys,a,fun i x => (r (i,x)).trans (e (i,x)),by rwa [y]⟩

/-- A list of exactly the distinct long spellings with the same bound. -/
theorem slice (big : Large s) (hw : size w ≤ (K:m.X)*s) (L : ℕ) :
    ∃ t : m.X, Large t ∧ t ≤ s ∧
    ∃ xs : List (Text h), xs.Nodup ∧
      (∀ x, x ∈ xs ↔ t < size x ∧ ∃ i, Written w i x) ∧
      ((xs.length:m.X)+1)*(L:m.X)*t ≤ s := by
  classical
  obtain ⟨t,g,u,ys,_,a,b⟩ := slice_occurrences big hw L
  refine ⟨t,g,u,(ys.map Prod.snd).dedup,List.nodup_dedup _,?_,?_⟩
  · intro x
    rw [List.mem_dedup,List.mem_map]
    constructor
    · rintro ⟨⟨i,y⟩,e,rfl⟩
      obtain ⟨p,q⟩ := (a i y).mp e
      exact ⟨p,i,q⟩
    · rintro ⟨p,i,q⟩
      exact ⟨(i,x),(a i x).mpr ⟨p,q⟩,rfl⟩
  have e := (List.dedup_sublist (ys.map Prod.snd)).length_le
  rw [List.length_map] at e
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr e) _) (nn _)) (nn _)) b

end
end Rank.Print
