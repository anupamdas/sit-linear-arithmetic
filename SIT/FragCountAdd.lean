import SIT.FragCountAPI

/-!
# Translation and additivity of first-level counts

The proof uses two positive first-level count graphs. Equality after
translation needs induction only along a bounded interval of positions.
-/
namespace SIT.FragCount.Valid
open FragDef Semantics FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
  {F : D → (D → Prop) → D → D} (hf : Valid H F)
  {Γ : Ctx D} {P Q : Γ.X → D → Prop} {t u k j d : Fn Γ}
include hf

theorem observe (ht : Num R Γ t) (hd : Num R Γ d) (hp : Test R Γ P)
    {A : Γ.X → D → Prop}
    (ha : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : Fn Δ},
      Num R Δ v → Both R Δ (fun x => A (r x) (v x))) :
    Both R Γ (fun x => A x (F (t x) (P x) (d x))) := by
  refine (hd.useUnique (G := fun x b => F (t x) (P x) (d x) = b)
    (F := A) ?_ ?_ ha).congr ?_
  · intro Δ r e b hb
    exact (hf.graph (ht.lift e) (hd.lift e) hb (hp.lift e)).yes
  · intro x
    exact ⟨_,hf.value_bound ..,rfl,fun _ _ e => e.symm⟩
  · intro x
    exact ⟨fun ⟨_,_,e,h⟩ => e.symm ▸ h,fun h => ⟨_,hf.value_bound ..,rfl,h⟩⟩

private def stage (H : R.Models i) (F : D → (D → Prop) → D → D)
    (t u k d : D) (P Q : D → Prop) (j : D) :=
  R.le j d → F t P (H.ring.addFn k j) = H.ring.addFn (F t P k) (F u Q j)

private theorem stage_def (hp : Test R Γ P) (hq : Test R Γ Q)
    (ht : Num R Γ t) (hu : Num R Γ u) (hk : Num R Γ k) (hd : Num R Γ d) (hj : Num R Γ j) :
    Both R Γ (fun x => stage H F (t x) (u x) (k x) (d x) (P x) (Q x) (j x)) := by
  apply (hj.le hd).imp
  apply hf.observe ht hk hp (A := fun x a => F (t x) (P x) (H.ring.addFn (k x) (j x)) =
    H.ring.addFn a (F (u x) (Q x) (j x)))
  intro Δ r e a ha
  apply hf.observe (hu.lift e) (hj.lift e) (hq.lift e) (A := fun y b =>
    F (t (r y)) (P (r y)) (H.ring.addFn (k (r y)) (j (r y))) = H.ring.addFn (a y) b)
  intro Θ s g b hb
  have eg := e.comp g
  exact hf.graph (ht.lift eg) ((hk.radd H hj).lift eg) ((ha.lift g).radd H hb) (hp.lift eg)

variable {σ : Val D} {x : Γ.X}

theorem value_add (hi : 1 ≤ i) (hx : Γ.sat σ x) (hp : Test R Γ P) (hq : Test R Γ Q)
    (ht : Num R Γ t) (hu : Num R Γ u) (hk : Num R Γ k) (hd : Num R Γ d)
    (le : R.le (H.ring.addFn (k x) (d x)) (R.len (t x))) (lu : R.le (d x) (R.len (u x)))
    (eq : ∀ j, H.ring.LT j (d x) → (P x (H.ring.addFn (k x) j) ↔ Q x j)) :
    F (t x) (P x) (H.ring.addFn (k x) (d x)) =
      H.ring.addFn (F (t x) (P x) (k x)) (F (u x) (Q x) (d x)) := by
  have h := hf.stage_def (Γ := Γ.push) (P := fun y => P y.1) (Q := fun y => Q y.1) (hp.lift Γ.ext) (hq.lift Γ.ext)
    (ht.lift Γ.ext) (hu.lift Γ.ext) (hk.lift Γ.ext) (hd.lift Γ.ext) (Num.last R Γ)
  let A (x : Γ.X) := stage H F (t x) (u x) (k x) (d x) (P x) (Q x)
  have start : A x R.zero := by
    intro _
    rw [hf.value_zero,← H.emb_zero,H.ring.add_zero,H.ring.add_zero]
  have step : ∀ j, A x j → A x (R.succ j) := by
    intro j ih l
    have se (a : D) : R.succ a = H.ring.addFn a (H.ring.emb 1) := by
      rw [H.add_eq, H.emb_one]
      rfl
    have lt : H.ring.LT j (d x) := (H.ring.lt_iff ..).mpr (by rw [← se]; exact l)
    have lj := H.ring.lt_of_lt_of_le ((H.ring.add_lt_left _ _ (k x)).mpr lt) le
    have v := hf.value_step hx hp lj
    have w := hf.value_step hx hq (H.ring.lt_of_lt_of_le lt lu)
    have arg : H.ring.addFn (k x) (R.succ j) = R.succ (H.ring.addFn (k x) j) := by
      rw [se,se,H.ring.add_assoc]
    rw [arg,v,w,ih (H.ring.le_of_lt lt)]
    by_cases y : Q x j
    · rw [if_pos y,if_pos ((eq j lt).mpr y),se,se,H.ring.add_assoc]
    · rw [if_neg y,if_neg (mt (eq j lt).mp y)]
  exact induct H hi hx h.yes (F := A) start step (d x) (H.ring.refl _)

theorem value_agree (hi : 1 ≤ i) (hx : Γ.sat σ x) (hp : Test R Γ P) (hq : Test R Γ Q)
    (ht : Num R Γ t) (hu : Num R Γ u) (hd : Num R Γ d)
    (le : R.le (d x) (R.len (t x))) (lu : R.le (d x) (R.len (u x)))
    (eq : ∀ j, H.ring.LT j (d x) → (P x j ↔ Q x j)) :
    F (t x) (P x) (d x) = F (u x) (Q x) (d x) := by
  have h := hf.value_add hi hx hp hq ht hu (Num.emb H Γ 0) hd
    (by rw [H.ring.zero_add]; exact le) lu (by intro j l; rw [H.ring.zero_add]; exact eq j l)
  rw [H.ring.zero_add,H.emb_zero,hf.value_zero,← H.emb_zero,H.ring.zero_add] at h
  exact h

end SIT.FragCount.Valid
