import Rank.Phases

/-!
# Exact total size, initial name terminator and last-piece conditions
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok} {J : Sheet m} {H : m.X} {K : ℕ}


omit [Engine.Wide m] in
theorem room_four (e : Large n) (r : m.X) :
    3*r+3*(r*n^3) ≤ r*n^4 := by
  have q : 6 ≤ n := by simpa using (e 6).le
  have a : 1 ≤ n^3 := one_le_pow₀ (show 1 ≤ n by counting)
  have b : r ≤ r*n^3 := le_mul_of_one_le_right (nn _) a
  have t := mul_le_mul_of_nonneg_left q (nn (r*n^3))
  rw [pow_succ n 3,← mul_assoc]
  rw [mul_comm _ 6] at t
  counting

namespace Phase
variable (h : Phase J K)
include h

theorem lengthen (e : Large n) (s : J.page*n^4+J.part < J.total)
    (b : size u ≤ 3*(J.page*n^3)) (t : (word A).length+2 ≤ K) :
    ∃ j, size (stack J.part (delay J K) j u (std m A)) = J.total := by
  have d : 11 ≤ J.page := by
    have l := h.part 11
    rw [Nat.cast_ofNat] at l
    exact l.le.trans h.smaller.le
  have a := (h.last_size t).trans (h.height.trans h.smaller.le)
  have q := cutSub_le J.page ((K:m.X)+20)
  change delay J K ≤ J.page at q
  have l : J.part + delay J K + (size u + 11) + size (ending (std m A)) ≤ J.total := by
    counting [room_four e J.page]
  obtain ⟨j,v⟩ := diff l
  refine ⟨j,?_⟩
  rw [stack,cat,opener_size h.part,cat,ticks_size,cat,core_size,cat,ticks_size]
  counting

theorem issue (e : Large n) (s : J.page*n^4+J.part < J.total)
    (v : Staged J.page n K A) : ∃ w : T m, J.Issued A w := by
  obtain ⟨t,u,a,b,f,_,g⟩ := v
  obtain ⟨j,l⟩ := h.lengthen e s f t
  let w := stack J.part (delay J K) j u (std m A)
  have d : Placed J 0 w := h.place t g l
  have site : ∀ i, i < J.total → ¬m.lang.token w.code i .tick → Site J i := by
    intro i q s
    simpa only [zero_add] using d i (q.trans_eq l.symm) s
  refine ⟨w,stack_proves _ _ _ a b,l,?_,?_,?_,?_,?_⟩
  · rw [h.length,depth]; omega
  · intro i q
    rw [h.fixed]
    exact (initial (q.trans_eq (opener_size h.part).symm) _ _).mpr (first_spec h.part q)
  · intro i q
    have k : i < size (opener J.part) := by rw [opener_size h.part,← q]; exact lt_add_one _
    exact (initial k _ _).mpr (first_v h.part q)
  · intro i q s
    obtain ⟨r,u,k,p,z,_⟩ := site i q s
    exact ⟨_,u,k,p,z⟩
  · intro i q c u v
    by_contra bad
    exact ((site i q bad).terminal h.ready c).elim u v

end Phase

end
end Rank.Warp

