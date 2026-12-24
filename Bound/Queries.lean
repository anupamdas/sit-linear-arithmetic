import Bound.Reduct

/-! # Existential-prefix relations and local versus total replay -/
namespace SIT.Parikh
open Semantics FragBuss Rank.Ultra
noncomputable section

/-- Finite existential prefixes on genuinely bounded matrices. -/
inductive Sigma : Formula → Prop where
  | matrix {a} : a.bounded = true → Sigma a
  | existsVar {a} (j : ℕ) : Sigma a → Sigma (.ex j a)

inductive SigmaH : Functional.Formula → Prop where
  | matrix {a} : a.bounded = true → SigmaH a
  | existsVar {a} (j : ℕ) : SigmaH a → SigmaH (.ex j a)

theorem SigmaH.rich {a : Functional.Formula} (g : SigmaH a) : Sigma (raise a) := by
  induction g with
  | matrix h => exact .matrix ((raise_bounded _).trans h)
  | existsVar j _ ih => exact .existsVar j ih

variable {D : Type} {R : Ops D} {a b : Formula} {C : Theory}

theorem Sigma.up (U : Blocks.Domain R) (h : U.Initial) (g : Sigma a)
    (σ : Val U.El) (e : U.ops.sat σ a) : R.sat (U.lift σ) a := by
  induction g generalizing σ with
  | matrix b => exact (U.bounded h b σ).mp e
  | existsVar j _ ih =>
    obtain ⟨x,g⟩ := e
    have v := ih _ g
    rw [U.lift_set] at v
    exact ⟨x.val,v⟩

/-- A fixed unary formula, with all its parameter slots identified. -/
def holds (R : Ops D) (a : Formula) (x : D) := R.sat (fun _ => x) a

def LocalGoal (C : Theory) (a b : Formula) :=
  ∀ {D : Type} (R : Ops D), C R → ∀ x, holds R a x → ∃ w, holds R b w
def LocalBound (C : Theory) (a b : Formula) (d : ℕ) :=
  ∀ {D : Type} (R : Ops D), C R → ∀ x, holds R a x →
     ∃ w, R.le w (quota R.toOps x d) ∧ holds R b w

/-- The upper bound is extracted from the unbounded existence assertion. -/
theorem local_bounding (c : Stable C) (h : a.bounded = true) (g : Sigma b)
    (e : LocalGoal C a b) : ∃ d, LocalBound C a b d := by
  let P : Relation := fun R x _ _ w => holds R a x → holds R b w
  have move : Transfers P := by
    constructor
    · intro D R U s x _ _ w z y
      exact Sigma.up U s g _ (z ((U.bounded s h (fun _ => x)).mpr y))
    · intro F x _ _ w z
      apply Often.imp_iff.mpr
      exact fun q => (F.los b (fun i _ => w i)).mp (z ((F.los a (fun i _ => x i)).mpr q))
  have all : Total C P := by
    intro D R r x y
    by_cases v : holds R a x
    · obtain ⟨w,u⟩ := e R r x v
      exact ⟨R.zero,w,fun _ => u⟩
    · exact ⟨R.zero,R.zero,fun k => (v k).elim⟩
  obtain ⟨d,k⟩ := parikh c move all
  refine ⟨d,fun {D} R r x u => ?_⟩
  obtain ⟨_,w,_,v,z⟩ := k R r x R.zero
  rw [(c.small r).disc.add_zero] at v
  exact ⟨w,v,z u⟩

/-- Binary relations may assign their two inputs to any fixed groups of variables. -/
def slots (k : ℕ) (x y : D) : Val D := fun j => if j = k then x else y

def reads (R : Ops D) (a : Formula) (k : ℕ) (x y : D) := R.sat (slots k x y) a

theorem slot_lift (U : Blocks.Domain R) (x y : U.El) (k : ℕ) :
    U.lift (slots k x y) = slots k x.val y.val := by
  funext j
  by_cases e : j=k <;> simp [Blocks.Domain.lift,slots,e]

theorem slot_los (F : Family) (x y : F.Input) (a : Formula) (k : ℕ) :
    reads F.prod a k (el x) (el y) ↔ Often (fun i => reads (F.ops i) a k (x i) (y i)) := by
  have r : F.lift (fun i => slots k (x i) (y i)) = slots k (el x) (el y) := by
    funext j
    by_cases e : j=k <;> simp [Family.lift,slots,e]
  unfold reads
  rw [← r,F.los]

/-- The graph is tested on the input *formula code* and the code of the literal box. -/
def replay (P G : Formula) (k j : ℕ) : Relation :=
  fun R p a b q => reads R P k p a → reads R G j a b ∧ reads R P k q b

theorem replay_transfer (k j : ℕ) (h : a.bounded = true) (g : Sigma b) :
    Transfers (replay a b k j) where
  up := by
    intro D R U t x y v w z f
    have eq (s r : U.El) : reads U.ops a k s r ↔ reads R a k s.val r.val := by
      rw [reads,U.bounded t h,slot_lift]; rfl
    obtain ⟨d,u⟩ := z ((eq _ _).mpr f)
    have m := Sigma.up U t g (slots j y v) d
    rw [slot_lift] at m
    exact ⟨m,(eq _ _).mp u⟩
  down := by
    intro F x y v w z
    unfold replay at *
    simpa only [slot_los,Often.imp_iff,often_and] using z

def TotalReplay (C : Theory) (P G : Formula) (k j : ℕ) :=
  ∀ {D : Type} (R : Ops D), C R → ∀ p x, reads R P k p x →
    ∃ b q, reads R G j x b ∧ reads R P k q b

theorem total_bounding (k j : ℕ) (c : Stable C) (h : a.bounded = true) (g : Sigma b)
    (e : TotalReplay C a b k j) :
    ∃ d, Bounded C (replay a b k j) d := by
  apply parikh c (replay_transfer k j h g)
  intro D R r p x
  by_cases t : reads R a k p x
  · obtain ⟨b,q,y⟩ := e R r p x t
    exact ⟨b,q,fun _ => y⟩
  · exact ⟨R.zero,R.zero,fun v => (t v).elim⟩

end
end SIT.Parikh
