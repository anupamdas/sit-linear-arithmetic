import SIT.SharpPrior

/-! # Decoding the records of a completed tape -/
namespace SIT.Sharp.Split.Plan
open FragBuss
variable {D : Type} {R : Ops D} (H : R.Models 0) {p : Plan R}
    {w t j i a b c d : D} {side : Bool}

def Filled (p : Plan R) (w : D) :=
  ∀ i j, ¬ R.le p.ell i → ¬ R.le p.width j →
    ∃ d, p.tape w (R.succ (R.add (p.base i) j)) d ∧
      ((∃ e, R.le e (R.len p.pad) ∧ p.action i j w e) → p.action i j w d)

include H

theorem aboveSlot (p : Plan R) (side : Bool) (h : ¬R.le p.J i) :
    ¬ R.le p.loc (R.add (p.off side) i) :=
  lt_succ H (offBound H p side ((H.discrete.total ..).resolve_right h))

private theorem slot_cancel {s : Bool} (iok : ¬ R.le p.J i) (jok : ¬R.le p.J j)
    (e : R.add (p.off side) i = R.add (p.off s) j) : side = s ∧ i = j := by
  have distinct {x y : D} (lt : ¬ R.le p.J x)
      (eq : R.add R.zero x = R.add p.J y) : False := by
    rw [H.discrete.zero_add] at eq
    exact lt (eq.symm ▸ le_add H _ _)
  by_cases ss : side = s
  · subst s
    rw [H.discrete.add_comm (p.off side) i,H.discrete.add_comm (p.off side) j] at e
    exact ⟨rfl,H.discrete.add_cancel e⟩
  cases side <;> cases s
  · exact False.elim (ss rfl)
  · exact False.elim (distinct iok e)
  · exact False.elim (distinct jok e.symm)
  · exact False.elim (ss rfl)

private theorem readAction {s : Bool} (iok : ¬R.le p.J i)
    (old : p.line side w t i c)
    (h : p.write s w t (R.add (p.off side) i) a b d) :
    Blocks.Next R p.z p.b (p.part side a b) i c d := by
  obtain ⟨j,_,jok,e,m,_,prev,u⟩ := h
  obtain ⟨rfl,rfl⟩ := slot_cancel H iok jok e
  rw [line_unique H old prev]
  exact u

private theorem slot_advance (iok : ¬R.le p.J i) (e : p.ends w t a b)
    (old : p.line side w t i c)
    (h : p.action t (R.add (p.off side) i) w d) :
    Blocks.Next R p.z p.b (p.part side a b) i c d := by
  obtain ⟨u,_,v,_,ee,nxt⟩ := h
  obtain ⟨rfl,rfl⟩ := ends_unique H e ee
  rcases nxt with l | r | ⟨q,_⟩ | ⟨q,_⟩
  · exact readAction H iok old l
  · exact readAction H iok old r
  · exact False.elim (aboveSlot H p side iok (q.symm ▸ H.discrete.refl _))
  · exact False.elim (aboveSlot H p side iok (q.symm ▸ le_add H _ _))

/-- The rule on slot j+1 of a table uses its preceding counter.
It has a bounded answer whenever this preceding counter has the
required bound. -/
theorem Filled.advance (fill : p.Filled w)
    (pad : R.le (R.len p.z) (R.len p.pad)) (size : R.le p.b (R.len p.z))
    (jb : R.le (R.mul p.J p.b) (R.len p.z)) (pos : R.le R.one p.b)
    (lt : ¬R.le p.ell t) (e : p.ends w t a b)
    (sa : R.le a (R.len p.z)) (sb : R.le b (R.len p.z))
    (localLaw : Blocks.Local R (p.predicate side a b) p.b (p.part side a b))
    (iok : ¬R.le p.J i) (old : p.line side w t i c)
    (bd : R.le c (R.mul i p.b)) :
    ∃ d, p.line side w t (R.succ i) d ∧ Blocks.Next R p.z p.b (p.part side a b) i c d := by
  let l := H.discrete
  have il := (l.total i p.J).resolve_right iok
  have ib := l.trans (l.mul_mono p.b il) jb
  let j := R.add (p.off side) i
  have bound : ¬R.le p.width j := by
    intro h
    exact aboveSlot H p side iok (l.trans
      (l.trans (le_add H _ R.one) (le_add H _ R.one)) h)
  obtain ⟨v,small,nxt,_,_⟩ := Blocks.advance H localLaw size jb i c iok bd
  have write : p.write side w t j a b v :=
    ⟨_,div_bound H pos ib,iok,rfl,_,l.trans bd ib,old,nxt⟩
  have existsV : ∃ v, R.le v (R.len p.pad) ∧ p.action t j w v := by
    refine ⟨_,l.trans small pad,_,sa,_,sb,e,?_⟩
    cases side
    · exact .inl write
    · exact .inr (.inl write)
  obtain ⟨u,row,valid⟩ := fill t j lt bound
  refine ⟨u,.inr ⟨l.succ_ne_zero _,l.discrete iok,?_⟩,
    slot_advance H iok e old (valid existsV)⟩
  rw [show R.add (p.off side) (R.succ i) = R.succ j from (l.add_assoc ..).symm,
    show R.add (p.base t) (R.succ j) = R.succ (R.add (p.base t) j) from (l.add_assoc ..).symm]
  exact row

private theorem read_adjust (e : p.ends w t a b) (tail : R.le p.loc j)
    (h : p.action t j w d) : p.adjust w t j a b d := by
  obtain ⟨u,_,v,_,ee,nxt⟩ := h
  obtain ⟨rfl,rfl⟩ := ends_unique H e ee
  rcases nxt with ⟨i,_,lt,rfl,_⟩|⟨i,_,lt,rfl,_⟩|h
  · exact False.elim (aboveSlot H p false lt tail)
  · exact False.elim (aboveSlot H p true lt tail)
  · exact h

theorem Filled.update (fill : p.Filled w)
    (pad : R.le (R.len p.z) (R.len p.pad)) (lt : ¬R.le p.ell t) (e : p.ends w t a b)
    (sa : R.le a (R.len p.z)) (sb : R.le b (R.len p.z))
    (sd : R.le (middle R a b) (R.len p.z)) :
    (p.left w t a b ∧ p.ends w (R.succ t) a (middle R a b)) ∨
    (¬p.left w t a b ∧ p.ends w (R.succ t) (middle R a b) b) := by
  let l := H.discrete
  have tl : R.le t (R.len p.z) :=
    l.trans ((l.total ..).resolve_right lt) (len_le H _)
  have aux {u v : D} (su : R.le u (R.len p.z)) (sv : R.le v (R.len p.z))
      (choose : (p.left w t a b ∧ u = a ∧ v = middle R a b) ∨
        (¬p.left w t a b ∧ u = middle R a b ∧ v = b)) :
      p.ends w (R.succ t) u v := by
    have loc := le_add H p.loc R.one
    obtain ⟨i,left,hl⟩ := fill _ p.loc lt (lt_succ H loc)
    obtain ⟨j,right,hr⟩ := fill _ (R.succ p.loc) lt (l.succ_gt _)
    have lo : p.adjust w t p.loc a b i := read_adjust H e (l.refl _) (hl
      ⟨_,l.trans su pad,_,sa,_,sb,e,.inr (.inr (.inl ⟨rfl,choose.imp
        (fun f => ⟨f.1,f.2.1⟩) (fun f => ⟨f.1,f.2.1⟩)⟩))⟩)
    have hi : p.adjust w t (R.succ p.loc) a b j := read_adjust H e loc (hr
      ⟨_,l.trans sv pad,_,sa,_,sb,e,.inr (.inr (.inr ⟨rfl,choose.imp
        (fun f => ⟨f.1,f.2.2⟩) (fun f => ⟨f.1,f.2.2⟩)⟩))⟩)
    have ne : R.succ p.loc ≠ p.loc := fun h => l.succ_gt p.loc (by rw [h]; exact l.refl _)
    have i0 := (lo.resolve_right (fun h => ne h.1.symm)).2
    have j0 := (hi.resolve_left (fun h => ne h.1)).2
    have ij : i = u ∧ j = v := by
      rcases choose with ⟨h,rfl,rfl⟩|⟨h,rfl,rfl⟩
      · exact ⟨(i0.resolve_right (fun e => e.1 h)).2,(j0.resolve_right (fun e => e.1 h)).2⟩
      · exact ⟨(i0.resolve_left (fun e => h e.1)).2,(j0.resolve_left (fun e => h e.1)).2⟩
    exact .inr ⟨t,tl,rfl,ij.1 ▸ left,ij.2 ▸ right⟩
  by_cases h : p.left w t a b
  · exact .inl ⟨h,aux sa sd (.inl ⟨h,rfl,rfl⟩)⟩
  · exact .inr ⟨h,aux sd sb (.inr ⟨h,rfl,rfl⟩)⟩

end SIT.Sharp.Split.Plan
