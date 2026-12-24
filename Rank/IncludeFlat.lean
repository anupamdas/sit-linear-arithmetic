import Rank.IncludeFlatPacket

/-!
The polynomial-induction theory proves the pointwise implication from
the whole-word checker to the segmented one. Variable 3 contains the
printed proof and variable 2 the candidate conclusion. The proof integer
is preserved. Only the auxiliary witness assignment changes.
-/

namespace Rank.Whole

open SIT SIT.Semantics SIT.Form Blocks.Parser
open Blocks (S Proves)

theorem include_check (U : Theory) :
    Proves S (all 3 (all 2 (imp (Flat.printed U).check (printed U).check))) := by
  refine Blocks.complete (a := all 3 (all 2 (imp (Flat.printed U).check (printed U).check)))
    ⟨(Flat.printed U).wf,(printed U).wf⟩ ?_
  intro D _ M h σ p a
  obtain ⟨R,rfl,b,l,j⟩ := Blocks.expansion.mp h
  let m : Blocks.World := ⟨D,R,b,l⟩
  let τ := Semantics.set (Semantics.set σ 3 p) 2 a
  change m.M.sat τ (imp _ _)
  rw [Str.sat,Flat.reads U m,reads U m]
  exact Engine.FlatInclusion.functional (m := ⟨D,R,b,j⟩) U _ _

theorem include_box (U : Theory) (A : Fm) :
    Proves S (imp (Flat.box U A) (box U A)) := by
  refine Blocks.complete (a := imp (Flat.box U A) (box U A))
    ⟨Blocks.B_wf _ _,Blocks.B_wf _ _⟩ ?_
  intro D _ M h σ
  obtain ⟨R,rfl,b,l,j⟩ := Blocks.expansion.mp h
  let m : Blocks.World := ⟨D,R,b,l⟩
  change m.M.sat σ (imp _ _)
  rw [Str.sat,(Flat.reads U).box m,(reads U).box m]
  exact fun ⟨p,v⟩ => ⟨p,Engine.FlatInclusion.functional (m := ⟨D,R,b,j⟩) U _ _ v⟩

theorem flat_to_segmented_check :
    Proves S (all 3 (all 2 (imp (Flat.printed .pind).check (printed .pind).check))) :=
  include_check .pind

theorem flat_to_segmented (A : Fm) :
    Proves S (imp (Flat.box .pind A) (box .pind A)) :=
  include_box .pind A

end Rank.Whole
