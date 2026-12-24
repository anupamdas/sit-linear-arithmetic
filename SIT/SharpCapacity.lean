import SIT.SharpProducts
import SIT.SharpSearch
import SIT.FragModalCore

/-!
# Linear tape capacities and small index arithmetic in a level-zero model
-/
namespace SIT.Sharp
open FragBuss FragModal Semantics FragDef
variable {D : Type} {R : Ops D} (H : R.Models 0) {s j k a b x y z : D}
include H

theorem add_r (h : R.le x y) (z : D) : R.le (R.add x z) (R.add y z) :=
  (H.discrete.add_le ..).mp h

theorem add_l (z : D) (h : R.le x y) : R.le (R.add z x) (R.add z y) := by
  rw [H.discrete.add_comm z x,H.discrete.add_comm z y]
  exact add_r H h _

theorem mul_l (z : D) (h : R.le x y) : R.le (R.mul z x) (R.mul z y) := by
  rw [H.discrete.mul_comm z x,H.discrete.mul_comm z y]
  exact H.discrete.mul_mono _ h

theorem le_add (x y : D) : R.le x (R.add x y) :=
  (H.discrete.le_iff ..).mpr ⟨y,rfl⟩

theorem succ_mul (x y : D) : R.mul (R.succ x) y = R.add (R.mul x y) y := by
  rw [H.discrete.mul_comm,Functional.Ops.succ,H.discrete.mul_add,H.discrete.mul_one,
    H.discrete.mul_comm]

theorem succ_not_le (lt : R.le (R.succ x) y) : ¬ R.le y x :=
  fun h => H.discrete.succ_gt _ (H.discrete.trans lt h)

theorem lt_succ (le : R.le x y) : ¬ R.le (R.succ y) x :=
  fun h => H.discrete.succ_gt _ (H.discrete.trans h le)

theorem le_not_succ (lt : ¬ R.le (R.succ y) x) : R.le x y :=
  Classical.byContradiction fun h => lt (H.discrete.discrete h)

theorem double_plus (p : D) : R.le (R.succ (R.add p p))
    (R.mul (R.add p (H.ring.emb 2)) (R.add p (H.ring.emb 2))) := by
  have two : H.ring.emb 2 = R.add R.one R.one := by
    rw [← H.emb_one,← H.add_eq,H.ring.add_emb]
  let v := R.add p (H.ring.emb 2)
  have h : R.le (H.ring.emb 2) v := by
    unfold v
    rw [H.discrete.add_comm]
    exact le_add H _ _
  apply H.discrete.trans _ (mul_l H v h)
  rw [two,H.discrete.mul_add,H.discrete.mul_one]
  have h1 : R.le (R.succ p) v :=
    add_l H _ (by rw [two]; exact le_add H _ _)
  have h2 := add_r H (le_add H p (H.ring.emb 2)) (R.succ p)
  rw [Functional.Ops.succ,← H.discrete.add_assoc] at h2
  exact H.discrete.trans h2 (add_l H _ h1)

/-- For later extraction of the very exponent used by the relational
polynomial replay sentence. The only Nat induction is on the fixed rate. -/
theorem capacity (p : D) (c : Nat) :
    R.le (R.succ (R.mul (H.ring.emb c) (R.len p)))
      (R.len (power H.ring (H.ring.addFn p (H.ring.emb 2)) (2*c))) := by
  rw [H.add_eq]
  let v := R.add p (H.ring.emb 2)
  let q := R.mul v v
  have big : R.le (R.succ (R.len p)) (R.len q) := by
    rw [← H.len_odd]
    exact H.len_mono (double_plus H p)
  have qne : q ≠ R.zero := by
    intro e
    rw [e,H.len_zero] at big
    exact succ_not_le H big (H.discrete.least _)
  induction c with
  | zero =>
    rw [Nat.mul_zero,power,H.emb_one,H.len_one,H.emb_zero,H.discrete.mul_comm,
        H.discrete.mul_zero,H.discrete.succ_zero]
    exact H.discrete.refl _
  | succ c ih =>
    let u := power H.ring v (2*c)
    have une : u ≠ R.zero := by
      intro e
      change R.le _ (R.len u) at ih
      rw [e,H.len_zero] at ih
      exact succ_not_le H ih (H.discrete.least _)
    have lo := len_mul_lo H une qne
    have hh := H.discrete.trans (add_r H ih _) (add_l H _ big)
    have e : H.ring.emb (c+1) = R.succ (H.ring.emb c) := by
      rw [Functional.Ops.succ,← H.emb_one,← H.add_eq,H.ring.add_emb]
    rw [Nat.mul_succ,power,power,H.mul_eq,H.mul_eq,H.discrete.mul_assoc,e,succ_mul H]
    apply (H.discrete.add_le _ _ R.one).mpr
    have eq (x y : D) : R.add (R.succ x) (R.succ y) = R.succ (R.succ (R.add x y)) := by
      unfold Functional.Ops.succ
      rw [← H.discrete.add_assoc _ y,H.discrete.add_assoc x,H.discrete.add_comm R.one y,
        ← H.discrete.add_assoc]
    rw [eq] at hh
    exact H.discrete.trans hh lo

theorem polynomial (p : D) (c : Nat) (h : R.le (R.len x) (R.mul (H.ring.emb c) (R.len p))) :
    R.le x (power H.ring (H.ring.addFn p (H.ring.emb 2)) (2*c)) :=
  (H.discrete.total ..).resolve_right (fun bad =>
    succ_not_le H (capacity H p c) (H.discrete.trans (H.len_mono bad) h))

theorem div_exists (hb : R.le R.one b) (hs : R.le s (R.len z)) :
    ∃ j, R.le (R.mul j b) s ∧ ¬ R.le (R.mul (R.succ j) b) s := by
  let Γ0 := base D
  have h : Γ0.sat (fun _ => R.zero) () := trivial
  let Γ := Γ0.push.push
  let F : Γ.X → D → Prop := fun y i => R.le (R.mul i y.1.2) y.2
  have defn : Pred R Γ.push (fun y => F y.1 y.2) :=
    ((Num.last R Γ).mul ((Num.last R Γ0).lift (Γ0.push.ext.comp Γ.ext))).leS
      ((Num.last R Γ0.push).lift Γ.ext)
  have lo : R.le (R.mul R.zero b) s := by
    rw [H.discrete.mul_comm,H.discrete.mul_zero]
    exact H.discrete.least _
  obtain ⟨j,_,le,up⟩ := greatest H (F := F) (Ctx.assign (Ctx.assign h b) s) defn hs
    ⟨_,H.discrete.least _,lo⟩
  refine ⟨j,le,fun bad => up (R.succ j) ?_ (H.discrete.succ_gt _) bad⟩
  have h1 := mul_l H (R.succ j) hb
  rw [H.discrete.mul_one] at h1
  exact H.discrete.trans h1 bad

theorem div_mono (lo : R.le (R.mul j b) x) (hi : ¬ R.le (R.mul (R.succ k) b) y)
    (h : R.le x y) : R.le j k :=
  Classical.byContradiction fun n => hi (H.discrete.trans
    (H.discrete.mul_mono _ (H.discrete.discrete n)) (H.discrete.trans lo h))

theorem div_bound (hb : R.le R.one b) (lo : R.le (R.mul j b) x) : R.le j x := by
  have h := mul_l H j hb
  rw [H.discrete.mul_one] at h
  exact H.discrete.trans h lo

end SIT.Sharp
