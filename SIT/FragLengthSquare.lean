import SIT.FragLengthDef
import SIT.FragDefFun

/-!
# Quadratic storage in the bit-length of a position

The inequality |n|(|n|+1) ≤ 8n follows by a single first-level induction
constructing the length jumps up to |n|. Consequently a short table with
one |n|-bit entry per binary digit of n fits under a fixed power of 2t+1
when n ≤ |t|. None of the bounds assumes total exponentiation.
-/
namespace SIT.FragLength.Len
open Semantics
variable {D : Type} {M : Str D} {r : RingOps M} {L : Len r} {j p : D}

theorem Jump.raise (h : L.Jump j p)
    (b : M.le (r.mulFn (r.addFn j (r.emb 1)) j) (r.mulFn (r.emb 4) p)) :
    M.le (r.mulFn (r.addFn (r.addFn j (r.emb 1)) (r.emb 1)) (r.addFn j (r.emb 1)))
      (r.mulFn (r.emb 4) (r.mulFn (r.emb 2) p)) := by
  by_cases le : M.le j (r.emb 1)
  · have a : M.le (r.addFn j (r.emb 1)) (r.emb 2) := by
      simpa only [r.add_emb] using r.add_le_add le (r.refl (r.emb 1))
    have c := r.mul_le_mul (r.add_le_add a (r.refl (r.emb 1))) a
    have d := r.mul_le_mul (r.refl (r.emb 4))
      (r.mul_le_mul (r.refl (r.emb 2)) ((r.one_le_iff _).mpr h.ne_zero))
    rw [r.add_emb,r.mul_emb] at c
    rw [r.mul_emb,r.mul_emb] at d
    exact r.trans c (r.trans ((r.le _ _).mpr (by decide)) d)
  have a := r.discrete le
  rw [r.add_emb] at a
  rw [r.add_assoc,r.add_emb]
  have e := r.mul_le_mul (r.add_le_add (r.refl j) a) (r.refl (r.addFn j (r.emb 1)))
  rw [r.add_mul j j,r.mul_comm j] at e
  rw [r.two_mul,r.mul_add _ p p]
  exact r.trans e (r.add_le_add b b)

end SIT.FragLength.Len

namespace SIT.FragBuss.Ops.Models
open Semantics FragLength FragDef
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)

private def stage (n j : D) : Prop :=
  R.graphs.le j (H.lenOps.len n) →
  ∃ p, R.graphs.le p (H.ring.addFn (H.ring.mulFn (H.ring.emb 2) n) (H.ring.emb 1)) ∧
    H.lenOps.Jump j p ∧
    R.graphs.le (H.ring.mulFn (H.ring.addFn j (H.ring.emb 1)) j)
      (H.ring.mulFn (H.ring.emb 4) p)

private theorem stage_def {Γ : Ctx D} {n j : Fn Γ} (hn : Num R Γ n) (hj : Num R Γ j) :
    Sig R Γ (fun x => H.stage (n x) (j x)) := by
  have j' := hj.lift Γ.ext
  have p := Num.last R Γ
  have cap := ((Num.emb H Γ 2).rmul H hn).radd H (Num.emb H Γ 1)
  have lhs := (j'.radd H (Num.emb H _ 1)).rmul H j'
  have rhs := (Num.emb H _ 4).rmul H p
  refine ((hj.le hn.len).no.or (cap.bex (F := fun x p => H.lenOps.Jump (j x) p ∧
    R.le (H.ring.mulFn (H.ring.addFn (j x) (H.ring.emb 1)) (j x))
      (H.ring.mulFn (H.ring.emb 4) p)) ((j'.jump p H).and (lhs.le rhs)).yes)).congr ?_
  intro x
  constructor
  · rintro (h|h) l
    · exact (h l).elim
    · exact h
  intro h
  by_cases l : R.le (j x) (R.len (n x))
  · exact Or.inr (h l)
  · exact Or.inl l

noncomputable def cap (t : D) : D :=
  let a := H.ring.addFn (H.ring.mulFn (H.ring.emb 2) t) (H.ring.emb 1)
  let b := H.ring.mulFn a a
  let c := H.ring.mulFn b b
  H.ring.mulFn c c

variable (hi : 1 ≤ i)
include H hi

theorem len_le (n : D) : R.le (R.len n) n := by
  have ind := H.ind_iff (.le (.len (.var 0)) (.var 0)) (Formula.mono hi (by decide))
    (fun _ => n) (P := fun j => R.le (R.len j) j) (fun _ => Iff.rfl)
  apply ind _ _ n
  · rw [H.emb_zero,H.len_zero]
    exact H.ring.refl _
  · intro j h
    exact H.ring.trans (H.lenOps.len_step_le j)
      (H.ring.add_le_add h (H.ring.refl _))

private theorem stage_all (n j : D) : H.stage n j := by
  let Γ : Ctx D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
  have sat : Γ.sat (fun _ => n) () := trivial
  have dn := Num.last R Γ
  have hf := H.stage_def (dn.lift Γ.push.ext) (Num.last R Γ.push)
  apply induct H hi (F := fun (x : Γ.push.X) j => H.stage x.2 j) (Ctx.assign sat n) hf _ _ j
  · intro hn
    rw [← H.emb_zero] at hn ⊢
    refine ⟨_,H.lenOps.jump_zero.upper hn,H.lenOps.jump_zero,?_⟩
    rw [H.ring.mul_zero]
    exact H.ring.least _
  intro k h
  have e : R.succ k = H.ring.addFn k (H.ring.emb 1) := by rw [H.add_eq,H.emb_one]; rfl
  rw [e]
  intro hk
  obtain ⟨p,_,hp,b⟩ := h (H.ring.trans (H.ring.le_add_right _ _) hk)
  exact ⟨_,hp.double.upper hk,hp.double,hp.raise b⟩

theorem len_product (n : D) :
    R.le (H.ring.mulFn (H.ring.addFn (R.len n) (H.ring.emb 1)) (R.len n))
      (H.ring.mulFn (H.ring.emb 8) n) := by
  by_cases zero : n = H.ring.emb 0
  · rw [zero, H.emb_zero, H.len_zero, ← H.emb_zero, H.ring.mul_zero]
    exact H.ring.least _
  obtain ⟨p,_,hp,b⟩ := H.stage_all hi n (R.len n) (H.ring.refl _)
  have e : R.graphs.le p (H.ring.mulFn (H.ring.emb 2) n) := by
    rw [hp.le_iff,H.lenOps.even _ zero]
    exact H.ring.lt_succ _
  have f := H.ring.mul_le_mul (H.ring.refl (H.ring.emb 4)) e
  rw [← H.ring.mul_assoc,H.ring.mul_emb] at f
  exact H.ring.trans b f

theorem cap_bound (t : D) :
    R.le (H.ring.mulFn (H.ring.emb 8) (R.len t)) (R.len (H.cap t)) := by
  obtain ⟨p,hp⟩ := H.lenOps.jump_exists H.open_length (x := t) (j := R.len t) (H.ring.refl _)
  have pair {k q : D} (hq : H.lenOps.Jump k q) :
      H.lenOps.Jump (H.ring.mulFn (H.ring.emb 2) k) (H.ring.mulFn q q) := by
    rw [H.ring.two_mul,H.add_eq,H.mul_eq]
    exact H.jump_mul hi hq hq
  have hp8 := pair (pair (pair hp))
  rw [← H.ring.mul_assoc, H.ring.mul_emb,← H.ring.mul_assoc,H.ring.mul_emb] at hp8
  have l1 := hp.upper (x := t) (H.ring.refl _)
  have l2 := H.ring.mul_le_mul l1 l1
  have l4 := H.ring.mul_le_mul l2 l2
  exact H.ring.le_of_lt ((hp8.le_iff _).mp (H.ring.mul_le_mul l4 l4))

variable {n t : D}

theorem lin_bound (hn : R.le n (R.len t)) :
    R.le (H.ring.addFn n n) (R.len (H.cap t)) := by
  rw [← H.ring.two_mul]
  exact H.ring.trans (H.ring.mul_le_mul ((H.ring.le 2 8).mpr (by decide)) hn)
    (H.cap_bound hi _)

theorem square_bound (hn : R.le n (R.len t)) :
    R.le (H.ring.mulFn (H.ring.addFn (R.len n) (H.ring.emb 1)) (R.len n))
      (R.len (H.cap t)) :=
  H.ring.trans (H.len_product hi _) (H.ring.trans
    (H.ring.mul_le_mul (H.ring.refl _) hn) (H.cap_bound hi _))

end SIT.FragBuss.Ops.Models

namespace SIT.FragDef
open FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {Γ : Ctx D} {t : Fn Γ}

theorem Num.cap (ht : Num R Γ t) (H : R.Models i) : Num R Γ (fun x => H.cap (t x)) := by
  have a := ((Num.emb H _ 2).rmul H ht).radd H (Num.emb H _ 1)
  have b := a.rmul H a
  have c := b.rmul H b
  exact c.rmul H c

end SIT.FragDef
