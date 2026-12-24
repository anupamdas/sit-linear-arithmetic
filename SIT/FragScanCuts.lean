import SIT.FragLetter
import SIT.FragTableMark

/-! Single places and cuts for the weak model stream. -/
namespace SIT.FragScan
noncomputable section

open Semantics.RingOps
open FragTable (Model)
variable {m : Model} {a b c d p q u v x y : m.R.Word}
abbrev join (a b : m.R.Word) := m.stream.cat a b
scoped infixr:70 " ⋄ " => join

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
  obtain ⟨t,ht,e⟩ := FragWord.radix_split m.R m.ind (Word.sep m.R).radix x.radix h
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

def At (x p a : m.R.Word) : Prop := One a ∧ ∃ v, x = p ⋄ a ⋄ v

theorem At.endPos (p : m.R.Word) (ha : One a) : At (p ⋄ a) p a :=
  ⟨ha,m.stream.empty,by rw [rightId]⟩

theorem At.unique (h : At x p a) (k : At x q b) (e : p.scale = q.scale) :
    p = q ∧ a = b := by
  obtain ⟨ha,u,hu⟩ := h
  obtain ⟨hb,v,hv⟩ := k
  obtain ⟨hp,ht⟩ := FragWord.Word.same_cut m.ind (hu.symm.trans hv) e
  exact ⟨hp,(FragWord.Word.same_cut m.ind ht (ha.trans hb.symm)).1⟩

theorem At.append (h : At x p a) (y : m.R.Word) : At (x ⋄ y) p a := by
  obtain ⟨ha,u,rfl⟩ := h
  exact ⟨ha,u ⋄ y,by rw [assoc,assoc]⟩

theorem At.snoc (h : At (x ⋄ b) p a) (hb : One b) :
    At x p a ∨ (p = x ∧ a = b) := by
  obtain ⟨ha,u,e⟩ := h
  by_cases hu : u = m.stream.empty
  · rw [hu,rightId] at e
    exact Or.inr (end_unique e.symm ha hb)
  obtain ⟨v,d,rfl,hd⟩ := last hu
  rw [← assoc a, ← assoc p] at e
  exact Or.inl ⟨ha,v,(end_unique e hb hd).1⟩

theorem At.no_empty (h : At m.stream.empty p a) : False := by
  obtain ⟨ha,v,hv⟩ := h
  exact ha.ne (m.stream.unit (m.stream.unit hv.symm).2).1

def Pref (p x : m.R.Word) := ∃ u, x = p ⋄ u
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
end SIT.FragScan
