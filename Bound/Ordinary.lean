import Bound.Total
import SIT.OrdinarySIT

/-! # Parikh bounding and the obstruction for the literal H predicate -/
namespace SIT.Parikh
open Semantics FragBuss Words OrdinaryH.FunctionalBound
noncomputable section

abbrev UnaryRelation (a : Functional.Formula) {D : Type} (R : Functional.Ops D) (x : D) :=
  R.sat (fun _ => x) a

/-- Bounded-input and Σ₁-output local bounding in the reduct language. -/
theorem H_local {a b : Functional.Formula}
    (h : a.bounded = true) (g : SigmaH b)
    (e : ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
      ∀ p, UnaryRelation a R p → ∃ q, UnaryRelation b R q) :
    ∃ d, ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
      ∀ p, UnaryRelation a R p → ∃ q, R.le q (quota R p d) ∧ UnaryRelation b R q := by
  have v : LocalGoal full (raise a) (raise b) := by
    intro D R r p y
    obtain ⟨q,z⟩ := e R.toOps r.1.disc (reduct_ind r) p ((raise_sat R _ _).mp y)
    exact ⟨q,(raise_sat R _ _).mpr z⟩
  obtain ⟨d,k⟩ := local_bounding full_stable ((raise_bounded a).trans h) g.rich v
  refine ⟨d,fun {D} R r u p y => ?_⟩
  obtain ⟨q,l,z⟩ := k (expand R) (expand_full r u) p ((raise_sat _ _ _).mpr y)
  exact ⟨q,l,(raise_sat _ _ _).mp z⟩

theorem quota_bound {D : Type} (R : Functional.Ops D) (r : R.Discrete)
    (σ : Val D) (d : ℕ) : R.eval σ (bound d) = quota R (σ 3) d := by
  have t : R.eval σ (.add (.var 3) (UniformB.Inline.num 2)) =
      R.add (σ 3) (R.add R.one R.one) := by
    change R.add (σ 3) (R.succ (R.succ R.zero)) = _
    rw [r.succ_zero]
    rfl
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bound,UniformB.Inline.powTerm,Functional.Ops.eval,t,← bound,ih]
    rfl

/-- Derive the actual bounded replay matrix from D3, with no assumption
of a replay bound or proof transformation. -/
theorem H_local_d3_bound (A : Fm)
    (h : Provable Arithmetic.base (Form.imp (OrdinaryH.theory.box A)
      (OrdinaryH.theory.box (OrdinaryH.theory.box A)))) :
    ∃ d, (matrix A d).bounded = true ∧
      ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
        ∀ σ, R.sat σ (.all 3 (matrix A d)) := by
  have v : ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
      ∀ p, UnaryRelation (checks A) R p →
        ∃ q, UnaryRelation (checks (OrdinaryH.theory.box A)) R q := by
    intro D R r u p y
    obtain ⟨w,_,z⟩ := (sat_checks R r u _ A).mp y
    obtain ⟨q,l⟩ := (OrdinaryH.d3_iff A).mp h (model R r u) w z
    exact ⟨q.code,(sat_checks R r u _ _).mpr ⟨q,rfl,l⟩⟩
  obtain ⟨d,k⟩ := H_local (checks_bounded A) (.matrix (checks_bounded _)) v
  refine ⟨d,matrix_bounded _ _,fun {D} R r u σ => ?_⟩
  simp only [matrix,Functional.Ops.sat,UniformB.Inline.bind_sat R _ 3 (.var 7)
    (by decide) _ r.refl,Functional.Ops.eval,quota_bound R r,set_self,
    set_other (by decide : 3 ≠ 7)]
  intro p y
  obtain ⟨q,l,z⟩ := k R r u p ((sat_checks R r u _ _).mpr
    (by simpa only [set_self] using (sat_checks R r u _ _).mp y))
  refine ⟨q,l,(sat_checks R r u _ _).mpr ?_⟩
  simpa only [set_self] using (sat_checks R r u _ _).mp z

theorem full_standard : full standard := by
  refine ⟨(successor_stable 0).small (standard_models 0),?_⟩
  intro a _ i σ z s x
  induction x with
  | zero => exact z
  | succ x ih => exact s x ih

theorem sat_nat (A : Fm) (σ : Val ℕ) : standard.graphs.sat σ A ↔ Arithmetic.sat σ A := by
  induction A generalizing σ with
  | atom a => cases a <;> exact Iff.rfl
  | hole i => cases i
  | imp a b l r => exact imp_congr (l _) (r _)
  | iff a b l r => exact iff_congr (l _) (r _)
  | neg a l => exact not_congr (l _)
  | all i a l => exact forall_congr' fun n => l _
  | bd i j a l => exact forall_congr' fun n => imp_congr Iff.rfl (l _)

theorem H_accept (n : ℕ) :
    reads standard (raise test) 3 (proofCode [kLine n]) (code (kLine n)) := by
  rw [reads,raise_sat,test,OrdinaryH.functional.choose_spec.2 standard.toOps standard_discrete
    (reduct_ind full_standard),Functional.translate_sat,sat_nat,OrdinaryH.standard]
  exact Checker.checkCode_iff.mpr ⟨[],kLine n,rfl,rfl,.snoc .nil (.ax (Ax.k _ _))⟩

/-- Functional statement for the very same bounded test used by the H replay theorem. -/
theorem H_no_uniform (G : Functional.Formula) (j : ℕ) (g : SigmaH G)
    (sound : ∀ n b, standard.toOps.sat (slots j (code (kLine n)) b) G →
      b = code (OrdinaryH.theory.box (kLine n))) :
    ¬∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
      ∀ p a, R.sat (slots 3 p a) test → ∃ b q,
        R.sat (slots j a b) G ∧ R.sat (slots 3 q b) test := by
  intro valid
  apply unary_obstruction (G := raise G) (j := j) OrdinaryH.checker full_stable full_standard
    ((raise_bounded _).trans test_bounded) g.rich H_accept
    (fun n b y => sound n b ((raise_sat _ _ _).mp y))
  intro D R r p a y
  obtain ⟨b,q,f,u⟩ := valid R.toOps r.1.disc (reduct_ind r) p a ((raise_sat _ _ _).mp y)
  exact ⟨b,q,(raise_sat _ _ _).mpr f,(raise_sat _ _ _).mpr u⟩

/-- Relational Hilbert unprovability, also covering graph definitions
equivalent on all functional models to an existential-prefix formula. -/
theorem H_no_total (G : Fm) (f : Functional.Formula) (j : ℕ) (g : SigmaH f)
    (rep : ∀ {D : Type} (R : Functional.Ops D), R.Discrete → R.Induction →
      AtGraph R.graphs G (fun a b => R.sat (slots j a b) f))
    (sound : ∀ n b, standard.toOps.sat (slots j (code (kLine n)) b) f →
      b = code (OrdinaryH.theory.box (kLine n))) :
    ¬Provable Arithmetic.base (totalSentence OrdinaryH.checker G) := by
  intro h
  apply H_no_uniform f j g sound
  intro D R r u p a y
  have ok (x z : D) : R.sat (slots 3 x z) test ↔ FragModal.TestAt OrdinaryH.checker R.graphs x z :=
    (OrdinaryH.functional.choose_spec.2 R r u _).trans
      ((Functional.translate_sat _ _ _).trans (FragModal.sat_test _ _ _))
  have v := (sat_total _ _ _ (rep R r u) (fun _ => p)).mp
    (Str.sound r.models u.graphs h _)
  obtain ⟨b,q,c,w⟩ := v p a ((ok _ _).mp y)
  exact ⟨b,q,c,(ok _ _).mpr w⟩

end
end SIT.Parikh
