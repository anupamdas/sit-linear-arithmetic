import SIT.SharpTally

/-! # Word cuts over level-zero worlds using only the stream laws -/
namespace SIT.Sharp
noncomputable section

open Semantics.RingOps
variable {m : World} {a b c d p q u v x y : m.R.Word}
theorem assoc (x y z : m.R.Word) : (x ⋄ y) ⋄ z = x ⋄ y ⋄ z := m.stream.assoc ..
theorem rightId (x : m.R.Word) : x ⋄ m.stream.empty = x := m.stream.rightId _
theorem leftId (x : m.R.Word) : m.stream.empty ⋄ x = x := m.stream.leftId _
theorem scaleJoin (x y : m.R.Word) : (x ⋄ y).scale = m.R.mulFn x.scale y.scale := rfl

def One (a : m.R.Word) : Prop := a.scale = m.R.emb 16

theorem One.ne (h : One a) : a ≠ m.stream.empty := by
  intro e
  exact (by decide : (16 : Nat) ≠ 1) (m.R.inj (h.symm.trans ((Word.eq_empty _).mp e)))

theorem last (hx : x ≠ m.stream.empty) : ∃ p a, x = p ⋄ a ∧ One a := by
  have h := m.R.radix_least x.radix (mt (Word.eq_empty x).mpr hx)
  obtain ⟨t,ht,e⟩ := m.ind.split m.R (Word.sep m.R).radix x.radix h
  let u : m.R.Word := ⟨t,m.R.emb 0,ht,(m.R.pos_iff _).mpr ht.1.1⟩
  obtain ⟨p,a,he,hp⟩ := FragWord.Word.split_at m.ind (a := u) (c := x)
    (show m.M.le t x.scale by
      rw [← e]; exact m.R.le_mul_of_pos_left _ ((m.R.pos_iff _).mpr (Word.sep m.R).scale_ne))
  refine ⟨p,a,he,m.R.mul_left_cancel p.scale_ne ?_⟩
  change m.R.mulFn p.scale a.scale = m.R.mulFn p.scale (Word.sep m.R).scale
  rw [m.R.mul_comm p.scale (Word.sep m.R).scale]
  have e1 : m.R.mulFn (Word.sep m.R).scale p.scale = x.scale := by rw [← hp]; exact e
  exact (congrArg Word.scale he).symm.trans e1.symm

theorem end_unique (e : p ⋄ a = q ⋄ b) (ha : One a) (hb : One b) : p = q ∧ a = b := by
  have h : m.R.mulFn p.scale a.scale = m.R.mulFn q.scale b.scale := congrArg Word.scale e
  rw [← ha.trans hb.symm] at h
  exact FragWord.Word.same_cut m.ind e (m.R.mul_cancel a.scale_ne h)

theorem shorter (p : m.R.Word) (ha : One a) : m.R.LT p.scale (p ⋄ a).scale := by
  have h : m.R.LT (m.R.emb 1) a.scale := by
    rw [show a.scale = _ from ha]; exact (m.R.lt_emb ..).mpr (by decide)
  have e := (m.R.mul_lt_left _ _ _ p.scale_ne).mpr h
  rw [m.R.mul_one] at e
  exact e

theorem Pref.refl (x : m.R.Word) : Pref x x :=
  ⟨_,(rightId x).symm⟩
theorem Pref.le (h : Pref p x) : m.M.le p.scale x.scale := by
  obtain ⟨u,rfl⟩ := h; exact FragWord.Word.left_le_cat_scale m.ind _ _
theorem Pref.extend (h : Pref p x) (y : m.R.Word) : Pref p (x ⋄ y) := by
  obtain ⟨u,rfl⟩ := h; exact ⟨_,assoc ..⟩
theorem Pref.restrict (h : Pref p (x ⋄ y)) (e : m.M.le p.scale x.scale) : Pref p x := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,hv,_⟩ := FragWord.Word.compare_le m.ind h.symm e
  exact ⟨v,hv⟩
theorem Pref.eq (h : Pref p x) (e : p.scale = x.scale) : p = x := by
  obtain ⟨u,h⟩ := h
  exact (FragWord.Word.same_cut m.ind (h.symm.trans (rightId x).symm) e).1


end
end SIT.Sharp
