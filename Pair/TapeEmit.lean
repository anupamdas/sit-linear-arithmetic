import Pair.TapeRec

/-! # A sharp causal rule for all the rows in a single tape

Slot k in a row receives its high bit at 2k and its low bit at 2k+1.
The low bit is the outgoing carry. Within a row the columns are stored
right to left, so both the previous pair and both source columns have
higher bit addresses. No address arithmetic on large codes is needed.
-/
namespace Rank.PairScan.Writer
open SIT Engine
noncomputable section
variable {m : Engine} {n i j k u z : m.X} {P : m.X → Prop}

def major (p q r : Prop) : Prop := (p ∧ q) ∨ ((p ∨ q) ∧ r)
def parity (p q r : Prop) : Prop := (p ↔ q) ↔ r

theorem digit (m : Engine) (p q r : Prop) :
    2*unitBit m (major p q r) + unitBit m (parity p q r) =
    unitBit m p + unitBit m q + unitBit m r := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;>
    simp [major,parity,unitBit,a,b,c] <;> ring

def firstBit (n u i j : m.X) :=
  major (hi n u i (2*j)) (hi n u i (2*j+1)) (carry n u (i+1) j)

def secondBit (n u i j : m.X) :=
  parity (hi n u i (2*j)) (hi n u i (2*j+1)) (carry n u (i+1) j)

def want (n : m.X) (P : m.X → Prop) (u i j k z : m.X) : Prop :=
  (i=0 ∧ z=2*k ∧ P j) ∨
  ∃ d, d < m.R.len n ∧ i=d+1 ∧
    ((z=2*k ∧ firstBit n u d j) ∨ (z=2*k+1 ∧ secondBit n u d j))

def rule (n : m.X) (P : m.X → Prop) (z u : m.X) : Prop :=
  ∃ i, i ≤ m.R.len n ∧ ∃ j, j < n ∧ ∃ k, k ≤ 2*n ∧
    j < width n i ∧ k+j+1=2*width n i ∧ want n P u i j k z

section
variable {A : Type} [Variables m A] {v w x y b : A → m.X}

theorem hiScan (sn : Small n) (hv : m.Local v) (hw : m.Local w) (hx : m.Local x) :
    m.Scan (fun a => hi n (v a) (w a) (x a)) := by
  have sm : Small (2*n) := by simpa only [two_mul] using sn.add sn
  unfold hi width
  apply sm.ex
  scanning

theorem carryScan (sn : Small n) (hv : m.Local v) (hw : m.Local w) (hx : m.Local x) :
    m.Scan (fun a => carry n (v a) (w a) (x a)) := by
  have sm : Small (2*n) := by simpa only [two_mul] using sn.add sn
  unfold carry width
  apply Scan.and
  · scanning
  apply sm.ex
  scanning

theorem wantScan (sn : Small n) (sp : m.Scan P)
    (hv : m.Local v) (hw : m.Local w) (hx : m.Local x) (hy : m.Local y) (hb : m.Local b) :
    m.Scan (fun a => want n P (v a) (w a) (x a) (y a) (b a)) := by
  unfold want
  apply Scan.or
  · exact ((hw.eq (.fixed 0)).and ((hb.eq ((Local.fixed 2).mul hy)).and (sp.pre hx)))
  apply (length_small n).ex_lt
  apply Scan.and
  · scanning
  have t := hiScan sn (hv.lift (B := m.X)) (Local.last m) ((Local.fixed 2).mul hx.lift)
  have f := hiScan sn (hv.lift (B := m.X)) (Local.last m) (((Local.fixed 2).mul hx.lift).add (.fixed 1))
  have g := carryScan sn (hv.lift (B := m.X)) ((Local.last m).add (.fixed 1)) hx.lift
  apply Scan.or
  · apply Scan.and
    · scanning
    exact (t.and f).or ((t.or f).and g)
  · apply Scan.and
    · scanning
    exact (t.iff f).iff g

theorem ruleScan (sn : Small n) (sp : m.Scan P) :
    m.Scan (fun a : m.X × m.X => rule n P a.1 a.2) := by
  have sm : Small (2*n) := by simpa only [two_mul] using sn.add sn
  unfold rule width
  apply (length_small n).ex
  apply sn.ex_lt
  apply sm.ex
  apply Scan.and
  · scanning
  apply Scan.and
  · scanning
  apply wantScan sn sp <;> scanning

end

end
end Rank.PairScan.Writer
