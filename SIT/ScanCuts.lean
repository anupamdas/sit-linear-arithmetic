import SIT.UniformCat
import SIT.StandardWords

/-! Single places and cuts of arbitrary radix words. No length function is needed. -/
namespace SIT.Scan
open Semantics.RingOps
open Param (Model)
variable {m : Model} {a b c d p q u v x y : m.R.Word}
abbrev join (a b : m.R.Word) := (m.R.stream m.ind).cat a b
scoped infixr:70 " ⋄ " => join

theorem assoc (x y z : m.R.Word) : (x ⋄ y) ⋄ z = x ⋄ y ⋄ z := (m.R.stream m.ind).assoc ..
theorem rightId (x : m.R.Word) : x ⋄ (m.R.stream m.ind).empty = x := (m.R.stream m.ind).rightId _
theorem leftId (x : m.R.Word) : (m.R.stream m.ind).empty ⋄ x = x := (m.R.stream m.ind).leftId _
theorem scaleJoin (x y : m.R.Word) : (x ⋄ y).scale = m.R.mulFn x.scale y.scale := rfl

def One (a : m.R.Word) : Prop := a.scale = m.R.emb 16

theorem One.ne (h : One a) : a ≠ (m.R.stream m.ind).empty := by
  intro e
  exact (by decide : (16 : Nat) ≠ 1) (m.R.inj (h.symm.trans ((Word.eq_empty _).mp e)))

theorem last (hx : x ≠ (m.R.stream m.ind).empty) : ∃ p a, x = p ⋄ a ∧ One a := by
  have h := m.R.radix_least x.radix (mt (Word.eq_empty x).mpr hx)
  obtain ⟨t,ht,e⟩ := m.R.radix_split m.ind (Word.sep m.R).radix x.radix h
  let u : m.R.Word := ⟨t,m.R.emb 0,ht,(m.R.pos_iff _).mpr ht.1.1⟩
  obtain ⟨p,a,he,hp⟩ := Word.split_at m.ind (a := u) (c := x)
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
  exact Word.same_cut m.ind e (m.R.mul_cancel a.scale_ne h)

theorem shorter (p : m.R.Word) (ha : One a) : m.R.LT p.scale (p ⋄ a).scale := by
  have h : m.R.LT (m.R.emb 1) a.scale := by
    rw [show a.scale = _ from ha]; exact (m.R.lt_emb ..).mpr (by decide)
  have e := (m.R.mul_lt_left _ _ _ p.scale_ne).mpr h
  rw [m.R.mul_one] at e
  exact e

def At (x p a : m.R.Word) : Prop := One a ∧ ∃ v, x = p ⋄ a ⋄ v

theorem At.endPos (p : m.R.Word) (ha : One a) : At (p ⋄ a) p a :=
  ⟨ha,(m.R.stream m.ind).empty,by rw [rightId]⟩

theorem At.unique (h : At x p a) (k : At x q b) (e : p.scale = q.scale) :
    p = q ∧ a = b := by
  obtain ⟨ha,u,hu⟩ := h
  obtain ⟨hb,v,hv⟩ := k
  obtain ⟨hp,ht⟩ := Word.same_cut m.ind (hu.symm.trans hv) e
  exact ⟨hp,(Word.same_cut m.ind ht (ha.trans hb.symm)).1⟩

theorem At.append (h : At x p a) (y : m.R.Word) : At (x ⋄ y) p a := by
  obtain ⟨ha,u,rfl⟩ := h
  exact ⟨ha,u ⋄ y,by rw [assoc,assoc]⟩

theorem At.snoc (h : At (x ⋄ b) p a) (hb : One b) :
    At x p a ∨ (p = x ∧ a = b) := by
  obtain ⟨ha,u,e⟩ := h
  by_cases hu : u = (m.R.stream m.ind).empty
  · rw [hu,rightId] at e
    exact Or.inr (end_unique e.symm ha hb)
  obtain ⟨v,d,rfl,hd⟩ := last hu
  rw [← assoc a, ← assoc p] at e
  exact Or.inl ⟨ha,v,(end_unique e hb hd).1⟩

theorem At.no_empty (h : At (m.R.stream m.ind).empty p a) : False := by
  obtain ⟨ha,v,hv⟩ := h
  exact ha.ne ((m.R.stream m.ind).unit ((m.R.stream m.ind).unit hv.symm).2).1

end SIT.Scan

namespace SIT.UniformB
open Semantics.RingOps
open Param (Ctx WFun Proj Ext)
variable {Γ : Ctx} {x p a : WFun Γ}

theorem WNum.oneDigit (ha : WNum Γ a) (k : Constants Γ) :
    Pred Γ (fun m i => Scan.One (a m i)) := ha.scale.eq k.sixteen

theorem WNum.cut (hx : WNum Γ x) (k : Constants Γ)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFun Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m i => P m (ρ m i) (u m i) (v m i))) :
    Pred Γ (fun m i => ∃ u v, x m i = (m.R.stream m.ind).cat u v ∧ P m i u v) := by
  refine Pred.congr (Pred.exWord2 k hx.scale
    (q := fun m i u v => x m i = (m.R.stream m.ind).cat u v ∧ P m i u v)
    (by intro Δ ρ e u v hu hv; exact ((hx.lift e).cat hu hv).and (hp e hu hv))) ?_
  intro m i
  constructor
  · rintro ⟨u,_,v,_,h⟩; exact ⟨u,v,h⟩
  · rintro ⟨u,v,h,hp'⟩
    exact ⟨u,by rw [h]; exact Word.left_le_cat_scale m.ind _ _,
      v,by rw [h]; exact Word.right_le_cat_scale m.ind _ _,h,hp'⟩

end SIT.UniformB
