import SIT.SharpRound

/-! # The round rule reads only previously written cells -/
namespace SIT.Sharp.Split.Plan
open FragBuss
variable {D : Type} {R : Ops D} (H : R.Models 0) {p : Plan R}
    {w v t j i a b c d s : D} {side : Bool}
include H

theorem endAddr (p : Plan R) (s : D) :
    R.succ (R.add (p.base s) (R.succ p.loc)) = p.base (R.succ s) := by
  rw [base,base,succ_mul H,width]
  exact H.discrete.add_assoc ..

theorem offBound (p : Plan R) (side : Bool) (h : R.le i p.J) :
    R.le (R.add (p.off side) i) (R.add p.J p.J) := by
  apply H.discrete.trans (add_l H _ h)
  apply add_r H
  cases side
  · exact H.discrete.least _
  · exact H.discrete.refl _

private def Before (p : Plan R) (w v t j : D) :=
  ∀ i c, R.le i (R.add (p.base t) j) → (p.tape w i c ↔ p.tape v i c)

private theorem sameEnds (prior : Before p w v t j) :
    p.ends w t a b → p.ends v t a b := by
  rintro (h|⟨s,l,rfl,left,right⟩)
  · exact .inl h
  have up : R.le (R.succ (R.add (p.base s) (R.succ p.loc)))
      (R.add (p.base (R.succ s)) j) := by
    rw [endAddr H]
    exact le_add H ..
  have lo := H.discrete.trans (add_r H (add_l H (p.base s) (le_add H p.loc R.one)) R.one) up
  exact .inr ⟨_,l,rfl,(prior _ _ lo).mp left,(prior _ _ up).mp right⟩

private theorem sameLine (prior : Before p w v t j) (h : R.le (R.add (p.off side) i) j) :
    p.line side w t i c ↔ p.line side v t i c :=
  or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (prior _ _ (add_l H _ h))))

private theorem sameLineFull (prior : Before p w v t j) (full : R.le (R.add p.J p.J) j) :
    p.line side w t = p.line side v t := by
  funext i c
  apply propext
  by_cases l : R.le i p.J
  · exact sameLine H prior (H.discrete.trans (offBound H p side l) full)
  simp [line,l]

private theorem sameWrite (prior : Before p w v t j) :
    p.write side w t j a b d → p.write side v t j a b d := by
  rintro ⟨i,l,u,e,c,m,g,h⟩
  exact ⟨i,l,u,e,c,m,(sameLine H prior (e ▸ H.discrete.refl _)).mp g,h⟩

private theorem sameAdjust (prior : Before p w v t j) :
    p.adjust w t j a b d → p.adjust v t j a b d := by
  intro h
  have full : R.le (R.add p.J p.J) j := by
    rcases h with ⟨e,_⟩ | ⟨e,_⟩
    · rw [e]; exact le_add H ..
    · rw [e]; exact H.discrete.trans (le_add H _ R.one) (le_add H _ R.one)
  have eq : p.left w t a b = p.left v t a b := by
    unfold left load
    rw [sameLineFull H prior full]
  unfold adjust
  rw [← eq]
  exact h

private theorem sameAction (prior : Before p w v t j) :
    p.action t j w d → p.action t j v d := by
  rintro ⟨u,x,y,z,e,act⟩
  exact ⟨u,x,y,z,sameEnds H prior e,act.imp (sameWrite H prior)
    (Or.imp (sameWrite H prior) (sameAdjust H prior))⟩

theorem prior (p : Plan R) : NestedPrior R p.pad p.ell p.width p.action := by
  intro i j w v _ _ agree d
  exact ⟨sameAction H (p := p) agree,sameAction H (p := p) (fun a c l => (agree a c l).symm)⟩

theorem ends_unique (h : p.ends w t a b) (g : p.ends w t i j) : a = i ∧ b = j := by
  rcases h with ⟨h,u,v⟩|⟨s,_,e,l,r⟩ <;>
    rcases g with ⟨g,u',v'⟩|⟨s',_,e',l',r'⟩
  · exact ⟨u.trans u'.symm,v.trans v'.symm⟩
  · exact False.elim (H.discrete.succ_ne_zero s' (e'.trans h))
  · exact False.elim (H.discrete.succ_ne_zero s (e.trans g))
  · cases H.discrete.add_cancel (e.trans e'.symm)
    exact ⟨Row.unique H l l',Row.unique H r r'⟩

theorem line_unique (h : p.line side w t i c) (g : p.line side w t i d) : c = d := by
  rcases h with ⟨h,u⟩ | ⟨h,_,l⟩ <;> rcases g with ⟨g,v⟩|⟨g,_,r⟩
  · exact u.trans v.symm
  · exact False.elim (g h)
  · exact False.elim (h g)
  · exact Row.unique H l r

end SIT.Sharp.Split.Plan
