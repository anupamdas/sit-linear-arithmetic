import Pair.RowsStep

/-!
# All row totals of an arbitrary valid tape

A full row count is a difference of two prefix counts, so the sharp
test for a bit of its unary representation uses only two ledger queries.
-/
namespace Rank.PairScan
open SIT Rank.Engine
noncomputable section
open Classical
variable {m : Engine} {n i u : m.X} {P : m.X → Prop}

theorem pass_finish (t : Tape n P u) (R : HighLedger n u)
    {K : m.X → m.X} (a : ∀ i, Slice R (width n i) (width n i) (K i))
    (e : i < m.R.len n) :
    K i = 2*K (i+1) + unitBit m (carry n u (i+1) (width n (i+1))) + unitBit m (extra n u i) := by
  obtain ⟨x,_,y,_,f,g,p⟩ := pass_sum t R e
  rw [(a (i+1)).unique g,← p]
  rcases width_cases n i with d|d
  · have c : ¬2*width n (i+1) < width n i := not_lt.mpr d.le
    rw [extra,unitBit,if_neg (fun r => c r.1),add_zero]
    apply (a i).unique
    exact (show Slice R (width n i) (width n i) x from
      (congrArg (fun z => Slice R (width n i) z x) d).mpr f)
  · have c : 2*width n (i+1) < width n i := (lt_add_one _).trans_eq d.symm
    rw [extra,and_iff_right c]
    apply (a i).unique
    exact (congrArg (fun z => Slice R (width n i) z
      (x + unitBit m (hi n u i (2*width n (i+1))))) d).mpr (prefix_next f c)

theorem totals (h : m.Upper) (b : Small n) (L : Ledger m n P) (t : Tape n P u) :
    ∃ K : m.X → m.X, Totals n u K ∧ K 0 = L.f n ∧ m.Scan (fun x : m.X × m.X => x.2 < K x.1) := by
  have sm : Small (2*n) := by rw [two_mul]; exact b.add b
  have d : m.Scan (fun k : m.X => Sharp.Bit m.R u (2*k)) := by scanning
  obtain ⟨R⟩ := d.ledger h sm
  choose K bound a using fun i => slice_exists R (width_le n i) le_rfl
  refine ⟨K,⟨fun i _ => bound i,fun i e => pass_finish t R a e⟩,?_,?_⟩
  · have q := a 0
    have r := prefix_first L t R
    rw [width_zero] at q r
    exact q.unique r
  let F (z : m.X × m.X) := ∃ v, v ≤ 2*n ∧
    Slice R (width n z.1) (width n z.1) v ∧ z.2 < v
  have s : m.Scan F := by
    unfold F width
    apply sm.ex
    apply Scan.and
    · apply sliceScan <;> scanning
    scanning
  refine s.congr (fun z => ⟨?_,fun e => ⟨_,(a z.1).bound,a z.1,e⟩⟩)
  rintro ⟨v,_,g,f⟩
  rwa [(a z.1).unique g]

end
end Rank.PairScan
