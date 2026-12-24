import SIT.FragCountUnique

/-!
# Blocked running sums

For n = |t| and width w = |n| the outer table stores sums at multiples
of w. A full block transition is justified by a local w-step trace,
whose witness is chosen inside the sharp universal quantifier. A final
incomplete block keeps its own trace. Only these two kinds of packed
tables occur. The zero-width case n = 0 is handled separately.
-/
namespace SIT.FragCount
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)

open Classical in
noncomputable def inc (R : Ops D) (P : D → Prop) (j b : D) :=
  if P j then R.succ b else b

def Local (t : D) (P : D → Prop) (q : D) : Rule D :=
  fun j a b => inc R P (H.ring.addFn (slot H (R.len t) q) j) a = b

def Block (t : D) (P : D → Prop) : Rule D :=
  fun q a b => Rows H (H.cap t) (R.len t) (Local H t P q) a (R.len (R.len t)) b

def Count (t : D) (P : D → Prop) (d b : D) : Prop :=
  R.le d (R.len t) ∧ R.le b d ∧
  (R.len t = R.zero ∨
   ∃ q, R.le q (R.len t) ∧ ∃ r, R.le r (R.len t) ∧
     H.ring.addFn (slot H (R.len t) q) r = d ∧ H.ring.LT r (R.len (R.len t)) ∧
     ∃ a, R.le a (R.len t) ∧
       Rows H (H.cap t) (R.len t) (Block H t P) R.zero q a ∧
       Rows H (H.cap t) (R.len t) (Local H t P q) a r b)

variable {H} (hi : 1 ≤ i) {P : D → Prop} {t d b b' : D}
include hi

theorem Count.unique (u : Count H t P d b) (v : Count H t P d b') : b = b' := by
  by_cases z : R.len t = R.zero
  · have l := H.ring.trans u.2.1 u.1
    have l' := H.ring.trans v.2.1 v.1
    rw [z,← H.emb_zero] at l l'
    exact ((H.ring.le_zero_iff _).mp l).trans ((H.ring.le_zero_iff _).mp l').symm
  obtain ⟨q,_,r,_,e,l,a,_,g,f⟩ := u.2.2.resolve_left z
  obtain ⟨q',_,r',_,e',l',a',_,g',f'⟩ := v.2.2.resolve_left z
  obtain ⟨rfl,rfl⟩ := H.ring.division_unique (e.trans e'.symm) l l'
  have eq : a = a' := g.unique hi g' (fun sx sy => Rows.unique hi sx sy
    (fun ax ay => Eq.trans (Eq.symm ax) ay))
  subst a'
  exact f.unique hi f' (fun ax ay => Eq.trans (Eq.symm ax) ay)

variable (H)
theorem bound_len (t : D) : R.le (R.len t) (R.len (H.cap t)) :=
  H.ring.trans (H.ring.le_add_right _ _) (H.lin_bound hi (H.ring.refl _))

theorem bound_w (t : D) : R.le (R.len (R.len t)) (R.len (H.cap t)) :=
  H.ring.trans (H.len_le hi _) (bound_len H hi _)

theorem zero (t : D) (P : D → Prop) : Count H t P R.zero R.zero := by
  have least (x : D) : R.le R.zero x := by rw [← H.emb_zero]; exact H.ring.least _
  refine ⟨least _,H.ring.refl _,?_⟩
  by_cases z : R.len t = R.zero
  · exact Or.inl z
  have l : H.ring.LT R.zero (R.len (R.len t)) := by
    rw [← H.emb_zero,H.ring.pos_iff]
    exact fun e => z (((H.lenOps.zero_iff _).mp e).trans H.emb_zero)
  exact Or.inr ⟨R.zero,least _,R.zero,least _,
    by rw [zero_slot,← H.emb_zero,H.ring.zero_add],l,R.zero,least _,
    Rows.nil (bound_w H hi t) (least _),Rows.nil (bound_w H hi t) (least _)⟩

variable {H}
theorem Count.step (a : Count H t P d b) (l : H.ring.LT d (R.len t)) :
    Count H t P (R.succ d) (inc R P d b) := by
  have succ (x : D) : R.succ x = H.ring.addFn x (H.ring.emb 1) := by
    rw [H.add_eq,H.emb_one]; rfl
  have least (x : D) : R.le R.zero x := by rw [← H.emb_zero]; exact H.ring.least _
  have sd : R.le (R.succ d) (R.len t) := by rw [succ]; exact H.ring.discrete l
  have ib : R.le (inc R P d b) (R.succ d) := by
    rw [succ d]
    unfold inc
    split
    · rw [succ]; exact (H.ring.add_le _ _ _).mpr a.2.1
    · exact H.ring.trans a.2.1 (H.ring.le_add_right _ _)
  have il := H.ring.trans ib sd
  have z : R.len t ≠ R.zero := fun e => l (e.symm ▸ least d)
  obtain ⟨q,lq,r,lr,e,h,w,lw,g,f⟩ := a.2.2.resolve_left z
  have sr : R.le (R.succ r) (R.len (R.len t)) := by rw [succ]; exact H.ring.discrete h
  have sq : R.le (slot H (R.len t) (R.succ (R.succ r))) (R.len (H.cap t)) := by
    have sl := (H.ring.add_le _ _ (H.ring.emb 1)).mpr sr
    rw [slot,succ (R.succ r)]
    exact H.ring.trans (H.ring.mul_le_mul_right _ sl) (H.square_bound hi (H.ring.refl _))
  have st : Local H t P q r b (inc R P d b) := by unfold Local; rw [e]
  have f' := f.snoc hi il (H.ring.trans a.2.1 a.1)
    (H.ring.trans sr (bound_w H hi t)) sq st
  have e' : H.ring.addFn (slot H (R.len t) q) (R.succ r) = R.succ d := by
    rw [succ,← H.ring.add_assoc,e,succ]
  refine ⟨sd,ib,Or.inr ?_⟩
  rcases H.ring.lt_or_eq_of_le sr with s|s
  · exact ⟨q,lq,_,H.ring.trans sr (H.len_le hi _),e',s,w,lw,g,f'⟩
  rw [s] at e' f'
  have eq : slot H (R.len t) (R.succ q) = R.succ d := (next_slot _ _ _).trans e'
  have sq' : R.le (slot H (R.len t) (R.succ (R.succ q))) (R.len (H.cap t)) := by
    rw [next_slot,eq]
    exact H.ring.trans (H.ring.add_le_add sd (H.len_le hi _))
      (H.lin_bound hi (H.ring.refl _))
  have l' : R.le (R.succ q) (R.len t) :=
    H.ring.trans (H.ring.le_mul_of_pos_right _ (H.ring.lt_of_le_of_lt (H.ring.least _) h))
      (show R.le (slot H (R.len t) (R.succ q)) (R.len t) from by rw [eq]; exact sd)
  exact ⟨R.succ q,l',R.zero,least _,by rw [eq,← H.emb_zero,H.ring.add_zero],
    H.ring.lt_of_le_of_lt (least _) h,_,il,
    g.snoc hi il lw (H.ring.trans l' (bound_len H hi _)) sq' f',
    Rows.nil (bound_w H hi t) il⟩

end SIT.FragCount
