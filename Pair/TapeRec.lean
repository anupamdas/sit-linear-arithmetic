import Pair.Base

/-!
# Safe bit recursion with finitely many parameters

A sharp rule may depend on the address and the tape bits at higher
addresses. The capacity argument is always a witnessed length bound.
-/
namespace Rank.PairScan
open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Rank.Engine
noncomputable section
variable {m : Engine} {n : m.X} {f : m.X → m.X → Prop}

theorem bitRec (sf : m.Scan (fun x : m.X × m.X => f x.1 x.2)) (h : m.Upper)
    (b : Small n) (c : Sharp.Causal m.R n f) :
    ∃ u, m.R.len u ≤ n ∧ ∀ i, i < n → (Sharp.Bit m.R u i ↔ f i u) := by
  obtain ⟨l,d⟩ := sf
  obtain ⟨Γ,_,_,v,e⟩ := m.realize l
  obtain ⟨w,ew⟩ := b
  have g : Sharp.RuleDef m.R Γ (fun _ => f) :=
    fun {Δ _} r {i u} hi hu => d Δ (fun x => (i x,u x)) (e.map r) ⟨hi,hu⟩
  obtain ⟨u,t,_⟩ := Sharp.bitRec h (F := fun _ => f) v g ew c
  exact ⟨u,t.1,t.2⟩

end
end Rank.PairScan

namespace Rank.PairScan
open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Rank.Engine
noncomputable section
variable {m : Engine} {i j n r s : m.X}

/-- The interval [width, 2 * width) for a later row lies completely
before the interval for an earlier row. -/
theorem row_spacing (n : m.X) (ij : i < j) : 2*m.R.msp n j ≤ m.R.msp n i := by
  by_cases cutj : m.R.len n ≤ j
  · rw [cut cutj, mul_zero]; exact nn _
  obtain ⟨k, rfl⟩ := diff (step ij)
  have b : Small k := (length_small n).mono (le_add_self.trans (lt_of_not_ge cutj).le)
  rw [msp_add n (i+1) k b, msps]
  exact (mul_le_mul_of_nonneg_left (show m.R.msp _ _ ≤ _ from Blocks.Weak.msp_le m.basic ..)
    (nn 2)).trans (hfloor _).1

theorem row_unique (n r : m.X) (a : m.R.msp n i ≤ r) (b : r < 2*m.R.msp n i)
    (c : m.R.msp n j ≤ r) (d : r < 2*m.R.msp n j) : i = j := by
  rcases lt_trichotomy i j with ij|e|ji
  · exact (d ((row_spacing _ ij).trans a)).elim
  · exact e
  · exact (b ((row_spacing _ ji).trans c)).elim

end
end Rank.PairScan

namespace Rank.PairScan
open SIT Engine
noncomputable section
variable {m : Engine} {n i j k d e : m.X}

theorem slot_unique (a : j < width n i) (b : e < width n d)
    (c : k+j+1=2*width n i) (f : k+e+1=2*width n d) : i=d ∧ j=e := by
  have g : i=d := by
    unfold width at *
    exact row_unique n k (by counting) (by counting [nn j]) (by counting) (by counting [nn e])
  subst d
  exact ⟨rfl,by counting⟩

end
end Rank.PairScan
