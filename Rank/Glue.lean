import Rank.Jump

/-!
# Splicing two supplied tapes in polynomial induction

The high integer is multiplied by a length boundary. Only sharp tests
of existing integers are used to verify the low part.
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {i j v x q t : m.X}


private theorem cut_even (e : m.lang.boundary j v) (l : i < j) :
    m.R.msp (v+1) i = 2*m.R.msp (v+1) (i+1) := by
  obtain ⟨a,b⟩ := (edge ..).mp e
  let F (k : m.X) := m.R.msp (v+1) k = m.R.msp v k+1
  have f : m.Scan F := by unfold F; scanning
  have adv (k : m.X) (h : k < j) (g : F k) :
      F (k+1) ∧ m.R.msp (v+1) k = 2*m.R.msp (v+1) (k+1) := by
    unfold F at *
    have diff : m.R.msp v (k+1) ≠ m.R.msp (v+1) (k+1) := by
      have x := lcut v (k+1) (by rw [a]; exact step h)
      have y := lcut (v+1) (k+1) (by rw [b]; counting)
      intro d; rw [d] at x
      counting
    have separated := lt_or_gt_of_ne diff
    rcases shift_eq v k with r|r <;> rcases shift_eq (v+1) k with t|t
    · rcases separated with h|h <;> exfalso <;> counting
    · rcases separated with h|h <;> exfalso <;> counting
    · exact ⟨by counting,t⟩
    · rcases separated with h|h <;> exfalso <;> counting
  exact (adv i l (f.step_induction ((edge_bound e).mono l.le) (by simp [F,msp0])
    (fun k h g => (adv k (h.trans l) g).1))).2

theorem glued (e : m.lang.boundary j v) (h : i ≤ j)
    (a : x = q*(v+1)+t) :
    m.R.msp x i = q*m.R.msp (v+1) i + m.R.msp t i := by
  have f : m.Scan (fun k => m.R.msp x k = q*m.R.msp (v+1) k+m.R.msp t k) := by scanning
  refine f.step_induction ((edge_bound e).mono h) (by simpa only [msp0] using a) ?_
  intro k l g
  rw [cut_even e (l.trans_le h)] at g
  have p := shift_eq x k
  have r := shift_eq t k
  have init : m.R.msp x (k+1) ≤ q*m.R.msp (v+1) (k+1)+m.R.msp t (k+1) := by
    by_contra! bad
    rcases p with p|p <;> rcases r with r|r <;> counting
  apply init.antisymm
  by_contra! bad
  rcases p with p|p <;> rcases r with r|r <;> counting

theorem test_bit (x i : m.X) :
    Sharp.Bit m.R x i ↔ m.R.msp x i = 2*m.R.msp x (i+1)+1 := by
  rw [two_mul]; exact Iff.rfl

theorem low (e : m.lang.boundary j v) (l : i < j)
    (a : x = q*(v+1)+t) : Sharp.Bit m.R x i ↔ Sharp.Bit m.R t i := by
  rw [test_bit,test_bit,glued e l.le a,glued e (step l) a,cut_even e l]
  constructor <;> intro g <;> counting

theorem high (e : m.lang.boundary j v) (h : Small i)
    (a : x = q*(v+1)+t) (ht : m.R.len t ≤ j) :
    Sharp.Bit m.R x (j+i) ↔ Sharp.Bit m.R q i := by
  rw [← bit_shift x _ _ h,edge_floor e a ht]

theorem glued_length (e : m.lang.boundary j v) (a : x = q*(v+1)+t)
    (ht : m.R.len t ≤ j) :
    m.R.len x ≤ j+m.R.len q := by
  rcases le_total (m.R.len x) j with g|g
  · exact g.trans le_self_add
  have h := lcut x j g
  rw [edge_floor e a ht] at h
  counting

theorem glue (l : Small j) (ht : m.R.len t ≤ j) (q : m.X) :
    ∃ x, m.R.len x ≤ j+m.R.len q ∧
      (∀ i, i < j → (Sharp.Bit m.R x i ↔ Sharp.Bit m.R t i)) ∧
      ∀ i, Small i → (Sharp.Bit m.R x (j+i) ↔ Sharp.Bit m.R q i) := by
  obtain ⟨v,e⟩ := edge_exists l
  refine ⟨q*(v+1)+t,glued_length e rfl ht,?_,?_⟩
  · exact fun _ h => low e h rfl
  · exact fun _ h => high e h rfl ht


end
end Rank.Engine

