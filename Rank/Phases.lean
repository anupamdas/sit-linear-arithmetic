import Rank.LocalSites

/-!
# Positioning the middle part safely inside the first piece of each page
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok} {J : Sheet m} {H : m.X} {K : ℕ}


def depth (K : ℕ) := 2*K+40
def delay (J : Sheet m) (K : ℕ) := cutSub J.page ((K:m.X)+20)

structure Phase (J : Sheet m) (K : ℕ) : Prop where
  ready : J.Ready
  part : Large J.part
  smaller : J.part < J.page
  length : J.depth = depth K
  fixed : J.first=firstDigit J.part

namespace Phase
variable (h : Phase J K)
include h
theorem cast : (J.depth:m.X) = 2*(K:m.X)+40 := by
  rw [h.length,depth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]

theorem height : (J.depth:m.X) ≤ J.part := (h.part _).le
theorem full : 2*(K:m.X)+40 ≤ J.part := h.cast ▸ h.height

theorem align : (K:m.X)+20+delay J K = J.page :=
  cutSub_of_le (by counting [h.full,h.smaller,nn (K:m.X)])

theorem inner (e : Band J.page (K:m.X) w) :
    Placed J (J.part+delay J K) (core w) := by
  intro i l t
  obtain ⟨b,a,f,g⟩ := (core_band e).2 _ l t
  refine ⟨J.page+b,(Mult.self _).add a,?_,?_,.inr ?_,.inr (.inr ?_)⟩
  · counting [h.align,h.full]
  · counting [h.align]
  · counting [h.align,h.cast]
  counting [h.align]

theorem last_size (u : (word A).length+2 ≤ K) :
    size (ending (std m A)) ≤ (J.depth:m.X) := by
  have v : ((word A).length:m.X)+2 ≤ K := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (Nat.cast_le (α := m.X)).mpr u
  rw [ending_size,std,sw]
  counting [h.cast,nn (K:m.X)]

theorem place (v : (word A).length+2 ≤ K) (e : Band J.page (K:m.X) w)
    (y : size (stack J.part (delay J K) j w (std m A)) = J.total) :
    Placed J 0 (stack J.part (delay J K) j w (std m A)) := by
  apply (Placed.start J h.part).cat
  apply (Placed.ticks _ _ _).cat
  rw [zero_add,opener_size h.part,ticks_size]
  apply (h.inner e).cat
  apply (Placed.ticks _ _ _).cat
  apply Placed.stop h.ready (h.last_size v) h.height
  simp only [stack,Print.cat,opener_size h.part,ticks_size,add_assoc] at y ⊢
  exact y

end Phase

end
end Rank.Warp

