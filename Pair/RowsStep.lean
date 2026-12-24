import Pair.Base
import Pair.RowsPrefix

/-!
# Sharp verification of the halving pass

All row counts here are interval differences in a single ledger on
the high bits of the tape. That ledger is a parameter of the sharp
induction and need never be reconstructed in an induction step.
-/
namespace Rank.PairScan
open SIT Rank.Engine
noncomputable section
open Classical
variable {m : Engine} {n i j x u : m.X} {P : m.X → Prop}

abbrev HighLedger (n u : m.X) :=
  Ledger m (2*n) (fun k => Sharp.Bit m.R u (2*k))

theorem prefix_next {R : HighLedger n u} (a : Slice R (width n i) j x)
    (e : j < width n i) :
    Slice R (width n i) (j+1) (x + unitBit m (hi n u i j)) := by
  obtain ⟨k,g⟩ := diff (show j+1 ≤ 2*width n i by counting [nn j])
  have b : k < 2*n := by counting [nn j,width_le n i]
  have z : k+j+1=2*width n i := by counting
  apply a.extend z
  have v : hi n u i j ↔ Sharp.Bit m.R u (2*k) := by
    refine ⟨?_,fun h => ⟨k,b.le,z,h⟩⟩
    rintro ⟨y,_,c,d⟩
    rwa [show k=y by counting]
  unfold Ledger.Delta
  rcases R.step k b with ⟨h,f⟩|⟨h,f⟩
  · rw [unitBit,if_pos (v.mpr h),f]
  · rw [unitBit,if_neg (mt v.mp h),f,add_zero]

theorem prefix_first (L : Ledger m n P) (t : Tape n P u) (R : HighLedger n u) :
    Slice R (width n 0) n (L.f n) := by
  let F (i : m.X) := Slice R (width n 0) i (L.f i)
  have f : m.Scan F := by
    unfold F
    apply L.use (Local.id m) (Q := fun i v => Slice R (width n 0) i v)
    apply sliceScan <;> scanning
  refine f.step_induction L.small ?_ ?_
  · unfold F
    rw [L.init]
    exact slice_zero R (width_le ..)
  intro j hj a
  unfold F at *
  have c := prefix_next a (by rwa [width_zero])
  rcases L.step j hj with ⟨h,e⟩|⟨h,e⟩
  · rwa [← show L.f j + unitBit m (hi n u 0 j) = L.f (j+1) by
           rw [unitBit,if_pos ((t.first j hj).mpr h),e]]
  · rwa [← show L.f j + unitBit m (hi n u 0 j) = L.f (j+1) by
           rw [unitBit,if_neg (mt (t.first j hj).mp h),e,add_zero]]

theorem addBit_scan {A : Type} [Variables m A] {f g : A → m.X} {H : A → Prop}
    (d : m.Local f) (e : m.Local g) (k : m.Scan H) :
    m.Scan (fun x => f x = g x + unitBit m (H x)) := by
  apply ((k.and (d.eq (e.add (.fixed 1)))).or (k.neg.and (d.eq e))).congr
  intro x
  by_cases p : H x <;> simp only [p,unitBit,if_true,if_false,not_true_eq_false,not_false_eq_true,
    true_and,false_and,or_false,false_or,add_zero]

def PassOK (R : HighLedger n u) (i j : m.X) :=
  ∃ x, x ≤ 2*n ∧ ∃ y, y ≤ 2*n ∧
    Slice R (width n i) (2*j) x ∧ Slice R (width n (i+1)) j y ∧
    x = 2*y + unitBit m (carry n u (i+1) j)

theorem pass_def (R : HighLedger n u) (i : m.X) : m.Scan (PassOK R i) := by
  unfold PassOK
  apply R.small.ex
  apply R.small.ex
  apply Scan.and
  · apply sliceScan <;> scanning
  apply Scan.and
  · apply sliceScan <;> scanning
  apply addBit_scan
  · scanning
  · scanning
  unfold carry
  apply Scan.and
  · scanning
  apply R.small.ex
  scanning

theorem pass_sum (t : Tape n P u) (R : HighLedger n u) (e : i < m.R.len n) :
    PassOK R i (width n (i+1)) := by
  refine (pass_def R i).step_induction
    (R.small.mono (by counting [width_le n (i+1),nn n])) ?_ ?_
  · refine ⟨0,nn _,0,nn _,?_,slice_zero R (width_le ..),?_⟩
    · rw [mul_zero]
      exact slice_zero R (width_le ..)
    simp [carry,unitBit]
  rintro j hj ⟨x,_,y,_,f,g,p⟩
  have b : 2*j+1 < width n i := by
    rcases width_cases n i with d|d <;> counting
  have a := prefix_next (prefix_next f ((lt_add_one _).trans b)) b
  rw [show 2*j+1+1=2*(j+1) by ring] at a
  have c := prefix_next g hj
  exact ⟨_,a.bound,_,c.bound,a,c,by counting [t.step i e j hj]⟩

end
end Rank.PairScan
