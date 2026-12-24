import Rank.Metric

/-!
# Changes in adjacent bits and active positions
-/

namespace Rank.Binary

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (A : Binary K) {x i : K}

def part (x i : K) := A.fl (x/A.P i)
def bit (x i : K) := A.part x i = 2*A.part x (i+1)+1
def change (x i : K) := ¬ (A.bit x i ↔ A.bit x (i+1))

theorem part_int (x i : K) : A.Z (A.part x i) := A.floor_int _

theorem part_le (x i : K) : A.part x i * A.P i ≤ x :=
  (le_div_iff₀ (A.ppos _)).mp (A.floor_le _)

theorem part_lt (x i : K) : x < (A.part x i + 1) * A.P i :=
  (div_lt_iff₀ (A.ppos _)).mp (A.floor_gt _)

theorem bit_zero (x : K) (h : A.Z i) (b : ¬ A.bit x i) :
    A.part x i = 2*A.part x (i+1) := by
  have l := A.part_le x (i+1)
  have u := A.part_lt x (i+1)
  rw [A.psucc h] at l u
  let q := 2*A.part x (i+1)
  have c : A.Z q := A.mul A.two (A.part_int ..)
  change A.part x i ≠ q+1 at b
  by_cases g : x < (q+1)*A.P i
  · exact A.floor_eq c ((le_div_iff₀ (A.ppos _)).mpr (by linarith))
      ((div_lt_iff₀ (A.ppos _)).mpr g)
  exact (b (A.floor_eq (A.add c A.one) ((le_div_iff₀ (A.ppos _)).mpr (le_of_not_gt g))
    ((div_lt_iff₀ (A.ppos _)).mpr (by unfold q; linarith)))).elim

theorem pair_value (x : K) (h : A.Z i) :
    (A.part x i = 4*A.part x (i+2) ↔ (¬ A.bit x i ∧ ¬ A.bit x (i+1))) ∧
    (A.change x i →
      4*A.part x (i+2) + 1 ≤ A.part x i ∧ A.part x i ≤ 4*A.part x (i+2) + 2) := by
  by_cases p : A.bit x i <;> by_cases q : A.bit x (i+1)
  all_goals
    simp only [change,p,q,not_true_eq_false,not_false_eq_true,iff_false,iff_true,
      true_iff,false_iff,true_implies,false_implies,and_self,and_true,and_false,true_and,false_and]
    first | have a : A.part x i = 2*A.part x (i+1)+1 := p
          | have a := A.bit_zero x h p
    first | have e : A.part x (i+1) = 2*A.part x (i+1+1)+1 := q
          | have e := A.bit_zero x (A.add h A.one) q
    rw [show i+1+1 = i+2 by ring] at e
    repeat' constructor
    all_goals linarith

theorem seen (h : A.Z i) (v : A.visible x i) : A.bit x i ∨ A.bit x (i+1) := by
  by_contra g
  have d := (A.pair_value x h).1.mpr (not_or.mp g)
  have a := A.part_le x i
  have b := A.part_lt x i
  rw [d] at a b
  have f := A.nearest_best x (i+2) (A.part_int x (i+2))
  rw [A.pjump h] at f
  have m := le_trans v f
  apply not_lt.mpr m
  exact abs_lt.mpr ⟨by linarith [A.ppos i],by linarith⟩

theorem changed (h : A.Z i) (v : A.change x i) : A.visible x i := by
  obtain ⟨a,b⟩ := (A.pair_value x h).2 v
  have c := mul_le_mul_of_nonneg_right a (A.ppos i).le
  have d := mul_le_mul_of_nonneg_right b (A.ppos i).le
  have m := A.part_le x i
  have n := A.part_lt x i
  rw [visible,dist,trunc,A.pjump h]
  rcases le_or_gt (A.nearest x (i+2)) (A.part x (i+2)) with u|u
  · apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right u (A.ppos i).le]
  · apply le_trans _ (neg_le_abs _)
    have e := A.step (A.part_int ..) (A.nearest_int ..) u
    linarith [mul_le_mul_of_nonneg_right e (A.ppos i).le]

theorem active_below {t : K} (ht : A.Z t) (lx : 0 ≤ x) (b : x < A.P t)
    (h : A.active x i) : i = 0 ∨ i < t := by
  obtain ⟨hi,_,a⟩ := h
  refine a.imp_right (fun v => ?_)
  have e := le_trans v (A.zero_dist x (i+2))
  rw [abs_of_nonneg lx] at e
  exact lt_of_not_ge (fun g => (not_le.mpr (lt_of_le_of_lt e b)) (A.pmono ht hi g))

end Rank.Binary
