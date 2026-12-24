import SIT.LocalFrame
import SIT.LocalCat

/-! A least occurrence and a longest line exist in any nonempty
proof stream. No induction on a formula for the proof checker is used. -/
namespace SIT.Local
open Semantics RingOps
variable {m : Param.Model} {p a r : m.R.Word}

theorem prefix_le (h : (m.R.stream m.ind).segment p r a) : m.M.le r.scale p.scale := by
  obtain ⟨_,_,v,rfl⟩ := h
  exact m.R.trans (Word.left_le_cat_scale m.ind r a)
    (m.R.trans (Word.left_le_cat_scale m.ind _ _) (Word.left_le_cat_scale m.ind _ v))

theorem member_le (h : (m.R.stream m.ind).member p a) : m.M.le a.scale p.scale := by
  obtain ⟨r,_,_,v,rfl⟩ := h
  exact m.R.trans (Word.right_le_cat_scale m.ind r a)
    (m.R.trans (Word.left_le_cat_scale m.ind _ _) (Word.left_le_cat_scale m.ind _ v))

theorem first (m : Param.Model) (p a : m.R.Word) (h : (m.R.stream m.ind).member p a) :
    ∃ r, (m.R.stream m.ind).segment p r a ∧
      ∀ s, (m.R.stream m.ind).segment p s a → m.M.le r.scale s.scale := by
  have k := frame.const m p a
  have pp := frame.first m p a
  have aa := frame.second m p a
  have ix := frame.index m p a
  have e : Pred (frame m p a) (fun i => ∃ r : m.R.Word, m.M.le r.scale p.scale ∧
      (m.R.stream m.ind).segment p r a ∧ r.scale = i) := by
    apply Pred.exWord k pp.scale
    intro Δ f hf r hr
    exact ((pp.lift hf).segment hr (aa.lift hf) (k.lift hf)).and (hr.scale.eq (ix.lift hf))
  obtain ⟨r,hr⟩ := h
  obtain ⟨_,⟨u,_,hu,rfl⟩,lo⟩ := frame.least e ⟨_,r,prefix_le (m := m) hr,hr,rfl⟩
  exact ⟨u,hu,fun s hs => lo _ ⟨s,prefix_le (m := m) hs,hs,rfl⟩⟩

theorem longest (m : Param.Model) (p : m.R.Word) {a : m.R.Word}
    (h : (m.R.stream m.ind).member p a) :
    ∃ w, (m.R.stream m.ind).member p w ∧
      ∀ b, (m.R.stream m.ind).member p b → m.M.le b.scale w.scale := by
  have k := frame.const m p p
  have pp := frame.first m p p
  have ix := frame.index m p p
  have e : Pred (frame m p p) (fun i => ∃ w : m.R.Word, m.M.le w.scale p.scale ∧
      (m.R.stream m.ind).member p w ∧ w.scale = i) := by
    apply Pred.exWord k pp.scale
    intro Δ f hf w hw
    exact ((pp.lift hf).member hw (k.lift hf)).and (hw.scale.eq (ix.lift hf))
  obtain ⟨_,⟨u,_,hu,rfl⟩,hi⟩ := frame.greatest e ⟨_,a,member_le (m := m) h,h,rfl⟩ p.scale
    (by rintro _ ⟨w,hw,_,rfl⟩; exact hw)
  exact ⟨u,hu,fun b hb => hi _ ⟨b,member_le (m := m) hb,hb,rfl⟩⟩

end SIT.Local
