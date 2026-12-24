import SIT.FragBussRadix
import SIT.FragDef

/-!
# Two-sided definitions of the original scale tests

The only unbounded-by-length witness in the jump test is the predecessor.
Its uniqueness allows the same bounded existential to be used on either
side, handling the zero case separately. All positions have sharp bounds.
-/
namespace SIT.FragDef
open Semantics FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {Γ : Ctx D}
variable {p j : Fn Γ}

theorem Num.four (h : R.Models i) (Γ : Ctx D) : Num R Γ (fun _ => h.ring.emb 4) :=
  ⟨FragBuss.four,fun _ _ => rfl,fun σ _ _ => h.eval_four σ⟩

theorem Num.jump (hj : Num R Γ j) (hp : Num R Γ p) (h : R.Models i) :
    Both R Γ (fun x => h.lenOps.Jump (j x) (p x)) := by
  have p' := hp.lift Γ.ext
  have j' := hj.lift Γ.ext
  have z := Num.last R Γ
  have pred := z.succ.eq p'
  have len := z.len.eq j'
  have last := hp.len.eq hj.succ
  have yes := hp.bex (F := fun x v => R.succ v = p x ∧ R.len v = j x) (pred.and len).yes
  have no := hp.bex (F := fun x v => R.succ v = p x ∧ ¬ R.len v = j x) (pred.and len.neg).yes
  have cut : Both R Γ (fun x => ∃ v, R.le v (p x) ∧ R.succ v = p x ∧ R.len v = j x) := by
    refine ⟨yes, ((hp.eq (.zero _ _)).yes.or no).congr ?_⟩
    intro x
    constructor
    · rintro (e|⟨w,_,eq,ne⟩) ⟨v,_,ev,hv⟩
      · exact h.discrete.succ_ne_zero v (ev.trans e)
      · have we : w = v := h.discrete.add_cancel (eq.trans ev.symm)
        exact ne (we.symm ▸ hv)
    · intro bad
      by_cases e : p x = R.zero
      · exact Or.inl e
      obtain ⟨v,ev⟩ := h.discrete.predecessor e
      have b := (h.discrete.le_iff _ _).mpr ⟨_,ev⟩
      exact Or.inr ⟨v,b,ev,fun hv => bad ⟨v,b,ev,hv⟩⟩
  refine (cut.and last).congr ?_
  intro x
  rw [h.lenOps.jump_bounded]
  simp only [Ops.Models.add_eq,Ops.Models.emb_one,Ops.Models.len_eq]
  exact Iff.rfl

theorem Num.pow (hp : Num R Γ p) (h : R.Models i) (hi : 1 ≤ i) :
    Both R Γ (fun x => h.ring.Pow (p x)) := by
  refine (hp.find (F := fun x v => h.lenOps.Jump v (p x))
    ((Num.last _ _).jump (hp.lift Γ.ext) h)).congr ?_
  intro x
  constructor
  · rintro ⟨_,_,hv⟩
    exact h.jump_pow hi hv
  · intro a
    obtain ⟨v,hv⟩ := h.pow_jump hi a
    refine ⟨v,?_,hv⟩
    change R.graphs.le v (h.lenOps.len (p x))
    rw [hv.2]
    exact h.ring.le_add_right _ _

theorem Num.radix (hp : Num R Γ p) (h : R.Models i) (hi : 1 ≤ i) :
    Both R Γ (fun x => h.ring.Radix (p x)) := by
  refine (hp.find (F := fun x v => h.lenOps.Jump (R.mul v (h.ring.emb 4)) (p x))
    (((Num.last _ _).mul (Num.four h _)).jump (hp.lift Γ.ext) h)).congr ?_
  intro x
  rw [h.radix_iff hi]
  constructor
  · rintro ⟨v,_,hv⟩
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    refine ⟨v,?_,hv⟩
    rw [← h.mul_eq] at hv
    exact hv.four_bound

theorem Num.wordDomain (hp : Num R Γ p) (h : R.Models i) (hi : 1 ≤ i) :
    Both R Γ (fun x => ∃ w : h.ring.Word, w.code = p x) := by
  refine Both.congr ?_ (fun x => (h.code_iff hi (p x)).symm)
  exact hp.find ((hp.lift Γ.ext).len.eq ((Num.last _ _).mul (Num.four h _)).succ)

end SIT.FragDef
