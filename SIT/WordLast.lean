import SIT.Locations
import SIT.RowStream
import SIT.ScanPairs
import SIT.Labels

/-! Last-line decomposition in any model, by bounded search for the
longest prefix ending on a line boundary. -/

namespace SIT.WordReplay
open Semantics RingOps Scan
open Param (Model)
variable {m : Model} {p r a b : m.R.Word}

theorem push_lt (r a : m.R.Word) :
    m.R.LT r.scale ((m.R.stream m.ind).push r a).scale :=
  m.R.lt_of_le_of_lt (Word.left_le_cat_scale m.ind r a)
    (shorter _ (show One (m.R.stream m.ind).sep from rfl))

theorem last_cut (m : Model) (p : m.R.Word) :
    let S := m.R.stream m.ind
    ∃ r a, S.breakAt r ∧ S.clean a ∧ p = S.cat r a := by
  let S := m.R.stream m.ind
  have k := Local.frame.const m p p
  have pp := Local.frame.first m p p
  have ix := Local.frame.index m p p
  let P := fun i => ∃ r : m.R.Word, m.M.le r.scale p.scale ∧
    ∃ a : m.R.Word, m.M.le a.scale p.scale ∧ S.breakAt r ∧ p = S.cat r a ∧ r.scale = i
  have defP : Local.Pred (Local.frame m p p) P := by
    apply Local.Pred.exWord k pp.scale
    intro Δ ρ e r hr
    apply Local.Pred.exWord (k.lift e) (pp.scale.lift e)
    intro Θ σ f a ha
    have h := e.comp f
    exact ((hr.lift f).breakAt (k.lift h)).and
      (((pp.lift h).cat (hr.lift f) ha).and ((hr.scale.lift f).eq (ix.lift h)))
  have occurs (r a : m.R.Word) (hr : S.breakAt r) (he : p = S.cat r a) : P r.scale :=
    ⟨r,he.symm ▸ Word.left_le_cat_scale m.ind r a,a,he.symm ▸ Word.right_le_cat_scale m.ind r a,
      hr,he,rfl⟩
  obtain ⟨_,⟨r,_,a,_,hr,he,rfl⟩,hi⟩ := Local.frame.greatest defP
    ⟨_,occurs S.empty p (Or.inl rfl) (S.leftId p).symm⟩ p.scale
    (by rintro _ ⟨_,h,_,_,_,_,rfl⟩; exact h)
  refine ⟨r,a,hr,?_,he⟩
  rintro ⟨u,v,h⟩
  have he' : p = S.cat (S.push r u) v := by
    rw [he,h,Lines.Stream.push]
    repeat rw [S.assoc]
  exact push_lt r u (hi _ (occurs _ _ (S.push_break r u) he'))

theorem last_line (h : (m.R.stream m.ind).breakAt p) :
    let S := m.R.stream m.ind
    p = S.empty ∨ ∃ r a, S.breakAt r ∧ S.clean a ∧ p = S.push r a := by
  rcases h with h | ⟨w,hw⟩
  · exact Or.inl h
  · obtain ⟨r,a,hr,ha,rfl⟩ := last_cut m w
    exact Or.inr ⟨r,a,hr,ha,hw⟩

theorem pref_member (h : Pref r p) (ha : (m.R.stream m.ind).member r a) :
    (m.R.stream m.ind).member p a := by
  obtain ⟨w,rfl⟩ := h
  exact (m.R.stream m.ind).member_left ha

theorem trans {q : m.R.Word} (h : Pref r p) (g : Pref p q) : Pref r q := by
  obtain ⟨v,rfl⟩ := g
  exact h.extend v

theorem push_pref (r a : m.R.Word) : Pref r ((m.R.stream m.ind).push r a) :=
  ((Pref.refl r).extend a).extend _

theorem pref_good {L : Lines.Labels m.R.Word} (h : Pref r p)
    (hb : (m.R.stream m.ind).breakAt r)
    (hg : (m.R.stream m.ind).good ((m.R.stream m.ind).ok L) p) :
    (m.R.stream m.ind).good ((m.R.stream m.ind).ok L) r := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨hb,fun _ _ he => hg.2 _ _ ((m.R.stream m.ind).segment_left he)⟩

end SIT.WordReplay
