import SIT.FragU
import SIT.FragCount

/-!
# Uniform bounded definitions of the length jump and bit tests

These formulas are common to all positive models. Only existence of
the indicated bounded witnesses is needed for their arithmetic meaning.
-/
namespace SIT.FragU
open FragBuss FragTable Semantics
variable {Γ : Ctx} {p j t : Fn Γ}

theorem Num.jump (hj : Num Γ j) (hp : Num Γ p) :
    Pred Γ (fun m x => m.h.lenOps.Jump (j m x) (p m x)) := by
  have h := hp.bind (F := fun m x v => m.O.succ v = p m x ∧ m.O.len v = j m x)
    (fun {_ _} e {_} hv => (hv.succ.eq (hp.lift e)).and (hv.len.eq (hj.lift e)))
  refine (h.and (hp.len.eq hj.succ)).congr ?_
  intro m x
  rw [m.h.lenOps.jump_bounded]
  simp only [Ops.Models.add_eq,Ops.Models.emb_one,Ops.Models.len_eq]
  exact Iff.rfl

theorem Num.pow (hp : Num Γ p) :
    Pred Γ (fun m x => m.R.Pow (p m x)) := by
  refine (hp.len.bind (F := fun m x v => m.h.lenOps.Jump v (p m x))
    (fun {_ _} e {_} hv => hv.jump (hp.lift e))).congr ?_
  intro m x
  constructor
  · rintro ⟨_,_,hv⟩
    exact m.h.jump_pow (Nat.le_refl 1) hv
  · intro a
    obtain ⟨v,hv⟩ := m.h.pow_jump (Nat.le_refl 1) a
    refine ⟨v,?_,hv⟩
    change m.M.le v (m.h.lenOps.len (p m x))
    rw [hv.2]
    exact m.R.le_add_right _ _

theorem Num.radix (hp : Num Γ p) :
    Pred Γ (fun m x => m.R.Radix (p m x)) := by
  refine (hp.len.bind (F := fun m x v => m.h.lenOps.Jump (m.O.mul v (m.R.emb 4)) (p m x))
    (fun {_ _} e {_} hv => (hv.mul (Num.emb _ 4)).jump (hp.lift e))).congr ?_
  intro m x
  rw [m.h.radix_iff (Nat.le_refl 1)]
  constructor
  · rintro ⟨_,_,hv⟩; exact ⟨_,hv⟩
  · rintro ⟨v,hv⟩
    refine ⟨v,?_,hv⟩
    rw [← m.h.mul_eq] at hv
    exact hv.four_bound

theorem Num.twice (ht : Num Γ t) : Num Γ (fun m x => FragCount.cap m.O (t m x)) :=
  (ht.add ht).succ

theorem Num.bit (ht : Num Γ t) (hj : Num Γ j) :
    Pred Γ (fun m x => FragMask.bit m.h (t m x) (j m x)) := by
  refine Pred.congr (P := fun m x => FragMask.Read m.h (t m x) (j m x) m.O.le) ?_
    (fun m _ => FragMask.bit_yes m.h (Nat.le_refl _) _ _)
  unfold FragMask.Read
  apply ht.twice.bind
  intro Δ r e p hp
  apply ((hj.lift e).jump hp).and
  apply (ht.lift e).bind
  intro Θ s f q hq
  apply (ht.lift (e.comp f)).bind
  intro Λ u g v hv
  have hp' := hp.lift (f.comp g)
  have hd := (Num.emb Λ 2).rmul hp'
  have hq' := (hq.lift g).rmul hd
  exact ((hq'.radd hv).eq (ht.lift ((e.comp f).comp g))).and ((hv.lt hd).and (hp'.le hv))

theorem Num.cap (ht : Num Γ t) : Num Γ (fun m x => m.h.cap (t m x)) := by
  have a := ((Num.emb _ 2).rmul ht).radd (Num.emb _ 1)
  have b := a.rmul a
  have c := b.rmul b
  exact c.rmul c

end SIT.FragU
