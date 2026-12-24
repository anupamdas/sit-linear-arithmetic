import Rank.ShiftRows

/-!
# Moving all temporary local computations
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos}


open Blocks.Plain

namespace Movement
variable (v' : Movement r J a)
include v'


theorem partial_count (l : i < r.m) :
    (relocate r J a).partialCount c i z x ↔ r.partialCount c i z x := by
  rw [v'.setup.partial,v'.original.partial]
  refine or_congr ?_ ?_
  · simp only [v'.atDigit l]
    rfl
  change (1 < r.h ∧ _) ↔ _
  refine and_congr_right fun g => exists_congr fun k => and_congr Iff.rfl
    (exists_congr fun u => ?_)
  change (u ≤ r.h ∧ _) ↔ _
  refine and_congr_right fun hu => exists_congr fun j => ?_
  change (j ≤ r.h ∧ _) ↔ _
  refine and_congr_right fun hj => exists_congr fun y => and_congr Iff.rfl ?_
  rw [v'.key g l]
  refine and_congr_right fun t => ?_
  rw [v'.dictionary g l t hj,v'.dictionary g l t hu]
  rfl

theorem total :
    (relocate r J a).atTotal σ j x ↔ r.atTotal σ j x := by
  simp only [v'.setup.totalAt,v'.original.totalAt,v'.setup.tuple,v'.original.tuple]
  rfl

theorem prev (l : j ≤ r.group) :
    (relocate r J a).previous σ j x ↔ r.previous σ j x := by
  rw [v'.setup.previous l,v'.original.previous l]
  simp only [v'.total]

theorem running (l : y ≤ r.m) (b : j < r.group) :
    (relocate r J a).running c σ z y x j ↔ r.running c σ z y x j := by
  rw [v'.setup.running,v'.original.running]
  change (z+j*r.h < y → _) ↔ _
  refine imp_congr_right fun d => ?_
  have q := d.trans_le l
  simp only [show (relocate r J a).h=r.h from rfl,v'.partial_count q,v'.prev b.le,v'.total]
  rfl

theorem groupPrefix :
    (relocate r J a).groupPrefix c z y x ↔ r.groupPrefix c z y x := by
  rw [v'.setup.groupPrefix,v'.original.groupPrefix]
  refine and_congr Iff.rfl ?_
  change (y ≤ r.m ∧ _) ↔ _
  refine and_congr_right fun h => and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (exists_congr fun t => and_congr Iff.rfl
      (and_congr Iff.rfl (forall_congr' fun j => ?_)))))
  change (j < r.group → _) ↔ _
  exact imp_congr_right fun b => v'.running h b


end Movement


end
end Rank.Engine

