import SIT.SharpLetters
import SIT.SharpCensus
import SIT.SharpTally

/-! # The concrete token census used by the arity grammar -/
namespace SIT.Sharp.Grammar
open Words

noncomputable def tallies : Tallies where
  tally ts m x := Census.count (m := m) (Letters ts) x.raw (m.h.size x)
  nil := by
    intro ts m
    rw [m.h.emb_zero]
    apply (letters_test ts).zero (size_bound m.stream.empty)
    intro i h
    rw [size_empty,m.h.emb_zero] at h
    exact (h (m.h.discrete.least _)).elim
  cat := by
    intro ts m a b
    have bound := size_bound (a ⋄ b)
    rw [size_cat,m.h.add_eq] at bound
    rw [size_cat,m.h.add_eq,m.h.add_eq]
    exact (letters_test ts).add bound
      (fun _ h => letters_left ts a b h) (fun _ _ => letters_right ts a b)
  one := by
    classical
    intro ts m t
    rw [size_token,m.h.emb_one,(letters_test ts).one]
    by_cases h : t ∈ ts
    · rw [if_pos ((letters_one ts m t).mpr h),if_pos h,m.h.emb_one]
    · rw [if_neg (mt (letters_one ts m t).mp h),if_neg h,m.h.emb_zero]
  ticks := by
    intro ts m x h e
    rw [m.h.emb_zero]
    apply (letters_test ts).zero (size_bound x)
    intro i _
    rw [e,letters_ticks]
    exact h
  read := by
    intro ts Γ x hx A hA
    exact (letters_test ts).read hx.raw hx.size hx.code (fun _ _ => size_bound _) (A := A) hA

end SIT.Sharp.Grammar
