import Pair.TapeEmit

/-! # Every requested value depends only on more significant bits -/
namespace Rank.PairScan.Writer
open SIT Engine
noncomputable section
variable {m : Engine} {n i j k u v z : m.X} {P : m.X → Prop}

theorem hi_agree (a : j < width n i) (b : z < 2*width n i)
    (e : ∀ t, z < t → t < 4*n → (Sharp.Bit m.R u t ↔ Sharp.Bit m.R v t)) :
    hi n u i j ↔ hi n v i j := by
  refine exists_congr fun l => and_congr_right (fun _ => and_congr_right fun f => ?_)
  exact e _ (by counting) (by counting [width_le n i,nn j])

theorem carry_agree (c : k+j+1=2*width n i) (b : z ≤ 2*k+1)
    (e : ∀ t, z < t → t < 4*n → (Sharp.Bit m.R u t ↔ Sharp.Bit m.R v t)) :
    carry n u i j ↔ carry n v i j := by
  refine and_congr_right fun r => exists_congr fun l =>
      and_congr_right (fun _ => and_congr_right fun f => ?_)
  exact e _ (by counting) (by counting [width_le n i])

theorem bits_agree (a : j < width n (i+1)) (c : k+j+1=2*width n (i+1))
    (b : z ≤ 2*k+1)
    (e : ∀ t, z < t → t < 4*n → (Sharp.Bit m.R u t ↔ Sharp.Bit m.R v t)) :
    (firstBit n u i j ↔ firstBit n v i j) ∧ (secondBit n u i j ↔ secondBit n v i j) := by
  have g : 2*width n (i+1) ≤ width n i := by
    rcases width_cases n i with t|t <;> counting
  have t : z < 2*width n i := by counting [nn j]
  have s := hi_agree (show 2*j < width n i by counting) t e
  have f := hi_agree (show 2*j+1 < width n i by counting) t e
  have p := carry_agree c b e
  unfold firstBit secondBit
  rw [propext s,propext f,propext p]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem want_agree (a : j < width n i) (c : k+j+1=2*width n i)
    (e : ∀ t, z < t → t < 4*n → (Sharp.Bit m.R u t ↔ Sharp.Bit m.R v t)) :
    want n P u i j k z ↔ want n P v i j k z := by
  refine or_congr Iff.rfl (exists_congr fun d =>
    and_congr_right fun _ => and_congr_right fun f => ?_)
  subst i
  exact or_congr (and_congr_right fun eq => (bits_agree a c
      (eq.le.trans le_self_add) e).1)
    (and_congr_right fun eq => (bits_agree a c eq.le e).2)

theorem causal (n : m.X) (P : m.X → Prop) : Sharp.Causal m.R (4*n) (rule n P) := by
  intro z u v _ h
  refine exists_congr fun i => and_congr Iff.rfl (exists_congr fun j =>
    and_congr Iff.rfl (exists_congr fun k =>
      and_congr Iff.rfl (and_congr_right fun a =>
        and_congr_right fun c => ?_)))
  exact want_agree a c (fun t l b => h t l b)

end
end Rank.PairScan.Writer
