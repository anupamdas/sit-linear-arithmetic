import Rank.Metric

/-!
# Transport of sparse positions under the easy arithmetic operations

A quiet run forces the nearest multiple to stay put. The run may have
nonstandard length. Its persistence is one comparison induction of the
ambient arithmetic with the word as a fixed parameter.
-/

namespace Rank.Binary

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (A : Binary K) {x y i j s t : K}

theorem exp_trunc {f g : K → K} (h : Expression A.fl A.P f) (e : Expression A.fl A.P g) :
    Expression A.fl A.P (fun j => A.trunc (f j) (g j)) :=
  ((h.div e.exp).add ((Expression.val 1).div (.val 2))).round.mul e.exp

theorem exp_dist {f g : K → K} (h : Expression A.fl A.P f) (e : Expression A.fl A.P g) :
    Expression A.fl A.P (fun j => A.dist (f j) (g j)) :=
  (h.sub (A.exp_trunc h e)).mag

theorem quiet (hs : A.Z s) (ht : A.Z t) (lo : 0 ≤ s) (hi : s+1 ≤ t)
    (silent : ∀ j, A.Z j → s ≤ j → j < t → ¬ A.visible x j) :
    A.dist x t ≤ A.P s := by
  have z : Expression A.fl A.P (fun j => A.dist x j) := A.exp_dist (.val x) .var
  apply A.induction z (.val (A.P s)) (A.add hs A.one) ht (by linarith) hi
  · have e := A.cap x (s+1)
    rw [A.psucc hs] at e
    linarith
  intro j hj a b h
  have m := A.sub hj A.one
  have e := A.invisible m (silent (j-1) m (by linarith) (by linarith))
  rw [sub_add_cancel,show j-1+2=j+1 by ring] at e
  rw [dist,← e]
  exact h

theorem locate (hi : A.Z i) (h : 2 ≤ i) (vis : A.P i/2 ≤ A.dist x (i+2)) :
    ∃ j, A.active x j ∧ |j-i| ≤ 2 := by
  by_contra none
  have q := A.quiet (x := x) (A.sub hi A.two) (A.add hi A.two)
    (by linarith) (by linarith)
    (fun j hj a b hit => none ⟨j,⟨hj,by linarith,.inr hit⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  rw [A.psub hi A.two,A.ptwo] at q
  linarith [A.ppos i]

theorem origin (x : K) : A.active x 0 := ⟨A.zero,le_rfl,.inl rfl⟩

theorem locate_bin {z : K} (h : A.active z i)
    (b : A.dist z (i+2) ≤ A.dist x (i+2) + A.dist y (i+2)) :
    ∃ j, (A.active x j ∨ A.active y j) ∧ |j-i| ≤ 2 := by
  obtain ⟨hi,lo,u⟩ := h
  rcases le_or_gt i 2 with e | e
  · exact ⟨0,.inl (A.origin _),abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have v : A.P i ≤ A.dist z (i+2) := u.resolve_left (by linarith)
  by_cases g : A.P i/2 ≤ A.dist x (i+2)
  · obtain ⟨j,w,c⟩ := A.locate hi e.le g
    exact ⟨j,.inl w,c⟩
  obtain ⟨j,w,c⟩ := A.locate (x := y) hi e.le (by linarith)
  exact ⟨j,.inr w,c⟩

theorem locate_add (h : A.active (x+y) i) :
    ∃ j, (A.active x j ∨ A.active y j) ∧ |j-i| ≤ 2 :=
  A.locate_bin h (A.sum_dist ..)

theorem locate_sub (h : A.active (x-y) i) :
    ∃ j, (A.active x j ∨ A.active y j) ∧ |j-i| ≤ 2 :=
  A.locate_bin h (A.diff_dist ..)

theorem div_dist (hi : A.Z i) (hj : A.Z j) (x : K) :
    A.dist (x/A.P j) i ≤ A.dist x (i+j) / A.P j := by
  apply le_trans (A.nearest_best _ _ (A.nearest_int x (i+j)))
  rw [dist,trunc,A.padd hi hj]
  have e : |x - A.nearest x (i+j) * (A.P i*A.P j)| / A.P j =
      |(x - A.nearest x (i+j) * (A.P i*A.P j)) / A.P j| := by
    rw [abs_div,abs_of_pos (A.ppos j)]
  rw [e,sub_div,←mul_assoc,mul_div_cancel_right₀ _ (A.ppos j).ne']

theorem floor_slack (x : K) : |A.fl x - x| ≤ 1 := by
  exact abs_le.mpr ⟨by linarith [A.floor_gt x],by linarith [A.floor_le x]⟩

theorem locate_shift (hj : A.Z j) (lj : 0 ≤ j) (h : A.active (A.fl (x/A.P j)) i) :
    i ≤ 2 ∨ ∃ k, A.active x k ∧ |k-(i+j)| ≤ 2 := by
  rcases le_or_gt i 2 with e|e
  · exact .inl e
  obtain ⟨hi,_,u⟩ := h
  have v : A.P i ≤ A.dist (A.fl (x/A.P j)) (i+2) := u.resolve_left (by linarith)
  have ms := A.unit_slack _ _ (i+2) (A.floor_slack (x/A.P j))
  have dd := A.div_dist (A.add hi A.two) hj x
  have ge := A.pmono A.two hi e.le
  rw [A.ptwo] at ge
  right
  apply A.locate (A.add hi hj) (by linarith)
  rw [A.padd hi hj,show i+j+2=i+2+j by ring]
  rw [mul_div_right_comm,← le_div_iff₀ (A.ppos j)]
  linarith

end Rank.Binary
