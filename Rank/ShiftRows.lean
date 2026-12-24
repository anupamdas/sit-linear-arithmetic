import Rank.Transport

/-!
# Transport of dictionary fields and rejection of unused bits
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos}


open Blocks.Plain

theorem Coincide.later (f : Coincide t u b (a+b) n) (l : b ≤ i) (e : i+w ≤ b+n) :
    Slice u (a+i) w x ↔ Slice t i w x := by
  obtain ⟨j,rfl⟩ := diff l
  rw [← add_assoc]
  exact (f.cut (by counting : j+w ≤ n)).transfer.symm

theorem Coincide.earlier (f : Coincide t u b (a+b) n) (l : b ≤ i) (e : i < b+n) :
    Sharp.Bit m.R u (a+i) → Sharp.Bit m.R t i := by
  obtain ⟨j,rfl⟩ := diff l
  rw [← add_assoc]
  exact (f _ (by counting : j < n)).mpr

namespace Movement
variable (v' : Movement r J a)
include v'


theorem dictionary (b : 1 < r.h) (l : i < r.m)
    (f : r.key i k) (g : j ≤ r.h) :
    (relocate r J a).dictionary c k j x ↔ r.dictionary c k j x := by
  rw [v'.setup.dictionary,v'.original.dictionary,addr]
  have e := v'.original.field_fits b v'.legal l f g
  apply (v'.rows c).later
  · rw [address]; exact le_self_add
  · change r.address k j+r.localWidth ≤ _
    counting [nn r.m]

theorem row_step (b : 1 < r.h) (l : i < r.m) (f : r.key i k) (g : j < r.h) :
    (relocate r J a).rowStep c i k j ↔ r.rowStep c i k j := by
  rw [v'.setup.rowStep g,v'.original.rowStep g]
  simp only [v'.recent l,v'.dictionary b l f g.le,v'.dictionary b l f (step g)]

theorem row (b : 1 < r.h) (l : i < r.m) :
    (relocate r J a).row c i ↔ r.row c i := by
  rw [v'.setup.row,v'.original.row]
  refine exists_congr fun k => and_congr Iff.rfl ?_
  rw [v'.key b l]
  refine and_congr_right fun g => ?_
  rw [addr,origin,add_assoc,add_assoc,add_le_add_iff_left,v'.dictionary b l g (nn _)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => ?_))
  change (j < r.h → _) ↔ _
  exact imp_congr_right fun e => v'.row_step b l g e

theorem in_row (b : 1 < r.h) :
    (relocate r J a).inRow (32*a+x) ↔ r.inRow x := by
  rw [v'.setup.inRow,v'.original.inRow]
  refine exists_congr fun i => ?_
  change (i < r.m ∧ _) ↔ _
  refine and_congr_right fun l => ?_
  simp only [v'.piece,v'.key b l,addr,add_le_add_iff_left,add_assoc,add_lt_add_iff_left]
  rfl

theorem table (c : Channel) (e : r.tableOK c) : (relocate r J a).tableOK c := by
  obtain ⟨g,h⟩ := v'.original.tableOK.mp e
  refine v'.setup.tableOK.mpr ⟨fun b i l p =>
    (v'.row b l).mpr (g b i l (v'.piece.mp p)),?_⟩
  intro t x y p
  rw [origin] at x
  rw [finish] at y
  obtain ⟨i,rfl⟩ := diff (le_self_add.trans x)
  have z := (add_le_add_iff_left _).mp x
  have f := (add_lt_add_iff_left _).mp y
  have u := (v'.rows c).earlier z (by rw [stop] at f; rw [base]; counting) p
  obtain ⟨b,d⟩ := h i z f u
  exact ⟨b,(v'.in_row b).mpr d⟩


end Movement


end
end Rank.Engine

