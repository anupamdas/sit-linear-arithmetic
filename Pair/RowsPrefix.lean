import Rank.OldCounts

/-!
# Counting prefixes in a reverse-addressed row

The fixed ledger reads the whole tape. An initial segment of the row of
width b occupies the interval ending at 2b. Counting it by an interval
difference lets induction inspect prefixes of varying lengths.
-/
namespace Rank.PairScan
open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Rank.Engine
noncomputable section
variable {m : Engine} {n b i k x y : m.X} {Q : m.X → Prop}

def Slice (L : Ledger m (2*n) Q) (b i x : m.X) : Prop :=
  ∃ k, k ≤ 2*n ∧ k+i = 2*b ∧ L.Delta k (2*b) x

variable {L : Ledger m (2*n) Q}

theorem sliceScan (L : Ledger m (2*n) Q) {A : Type} [Variables m A]
    {b i v : A → m.X} (hb : m.Local b) (hi : m.Local i) (hv : m.Local v) :
    m.Scan (fun z => Slice L (b z) (i z) (v z)) := by
  unfold Slice
  apply L.small.ex
  apply Scan.and
  · scanning
  · apply L.delta <;> scanning

theorem slice_exists (L : Ledger m (2*n) Q) (hb : b ≤ n) (hi : i ≤ b) :
    ∃ x, x ≤ i ∧ Slice L b i x := by
  obtain ⟨k,e⟩ := diff (show i ≤ 2*b by counting [nn b])
  obtain ⟨x,δ,w⟩ := L.diff (show k ≤ 2*b by counting [nn i]) (by counting)
  exact ⟨x,by counting, k,by counting [nn i],by counting,δ⟩

theorem slice_zero (L : Ledger m (2*n) Q) (hb : b ≤ n) :
    Slice L b 0 0 := ⟨2*b,by counting,add_zero _,L.self _⟩

theorem Slice.unique (a : Slice L b i x) (c : Slice L b i y) : x=y := by
  obtain ⟨k,_,u,d⟩ := a
  obtain ⟨l,_,v,f⟩ := c
  rw [show k = l from add_right_cancel (u.trans v.symm)] at d
  exact d.unique f

theorem Slice.bound (a : Slice L b i x) : x ≤ 2*n := by
  obtain ⟨_,_,_,d⟩ := a
  exact d.bound

theorem Slice.extend (a : Slice L b i x) (g : k+i+1=2*b)
    (l : L.Delta k (k+1) y) : Slice L b (i+1) (x+y) := by
  obtain ⟨s,w,e,d⟩ := a
  have v : s = k+1 := by counting
  rw [v] at d
  exact ⟨k,by counting,by counting,add_comm y x ▸ l.join d⟩

end
end Rank.PairScan
