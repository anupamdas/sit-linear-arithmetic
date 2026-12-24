import Rank.TrimReplaySteps

/-!
# No short ordinary refutation from the prepared interpretation

The finite scale lemma pays for the pool at the exact scale selected
for this input. The labelled structure may depend on the input. All
other uses of the line order are bounded tests in the ambient model.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain
open Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n s i j : m.X}
  {xs ys : List (T m)} {f : T m → T m} {L : MarksOn m} {ps fs : List Fm}

open ReplayScan

theorem no_short_from {P : Signal} (big : Large s) (stock : PreparedFor P s)
    (htest : ∀ L : MarksOn m, P m L → (∀ i, m.E (fun x => L i x)) → Accepts L ps fs)
    (K : ℕ) (a : Fm) (ha : a ∈ fs) (w : T m)
    (proof : From (halfRating (level m)) ps w (Warp.std m a)) :
    ¬size w ≤ (K:m.X)*s := by
  intro b
  obtain ⟨t,g,u,xs,_,allLong,fee⟩ := Print.slice big b Trim.cap
  have roots : ∀ x ∈ xs, Formed x ∧ size x ≤ size w := by
    intro x h
    obtain ⟨_,i,d⟩ := (allLong x).mp h
    exact ⟨(proof.steps i x d).1,line_size d⟩
  obtain ⟨ys,f,cost,r⟩ := Trim.prune g xs roots
  have c : (ys.length:m.X) ≤ ((xs.length:m.X)+1)*(Trim.cap:m.X) := by
    have d := Nat.cast_le (α := m.X) |>.mpr cost
    rw [Nat.cast_mul,mul_comm] at d
    exact d.trans (mul_le_mul_of_nonneg_right le_self_add (nn _))
  have spent := (mul_le_mul_of_nonneg_right c (nn t)).trans fee
  have l : Linear s (size w) := ⟨K,b.trans_eq (mul_comm ..)⟩
  have tp : 1 ≤ t := (pos_iff.mp (by simpa using g 0))
  obtain ⟨L,h,e,v,q⟩ := stock t (size w) ys tp u spent r.pool l
  have D : Setup L ps fs w t (size w) xs ys f := ⟨g,allLong,r,htest L h e,v,q⟩
  have y := D.replay (e 4) proof proof.last
  rw [r.small (standard_size g a)] at y
  exact D.accept.out a ha y


end
end Rank.Gap.Check
