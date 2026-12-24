import SIT.FragWordLast

/-! Scale bounds for quantifying over the lines of an internal stream. -/

namespace SIT.FragWord
open Semantics
variable {D : Type} {M : Str D} {R : RingOps M} (ind : Laws M)

theorem segment_scale {p r a : R.Word} (h : (stream R ind).segment p r a) :
    M.le r.scale p.scale ∧ M.le a.scale p.scale := by
  obtain ⟨_,_,v,rfl⟩ := h
  have b := R.trans (Word.left_le_cat_scale ind (Word.cat ind r a) (RingOps.Word.sep R))
    (Word.left_le_cat_scale ind _ v)
  exact ⟨R.trans (Word.left_le_cat_scale ind r a) b,R.trans (Word.right_le_cat_scale ind r a) b⟩

theorem member_scale {p a : R.Word} (hm : (stream R ind).member p a) : M.le a.scale p.scale := by
  obtain ⟨_,h⟩ := hm
  exact (segment_scale ind h).2

end SIT.FragWord
