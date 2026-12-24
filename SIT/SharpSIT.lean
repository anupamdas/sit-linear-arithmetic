import SIT.SharpCertify
import SIT.SharpLocalReady
import SIT.SharpInvariant

/-!
# Internal second incompleteness at level zero with MSP

The theory is exactly FragPositive.T 0. The test is Ordinary.checker,
with all-model specification Ordinary.structural and Ordinary.agrees.
The standard word checker is FragPositive.checkCode 0. The program lists,
depth and rates are fixed before the model and input proof are chosen.
-/
namespace SIT.Sharp
open FragDef FragBuss Semantics Form Words
noncomputable section

namespace Replay
variable {W : List Nat}

theorem supply (A : Fm) (d : Nat) (h : 8 ≤ d) (hd : Padded.fixedDepth ≤ d)
    (hw : 0 ∉ W) (L : Node.Library W) (P : Node.Projection.Tool W) (c : Axiom.Collection W) :
    Padded.Supply A W d (CertTape.cost d (L.names.batchRate (queries c).length + localRate L P))
      (Axiom.budget c hw + Padded.fixedRate W) := by
  intro m p _ u
  obtain ⟨q,g,done,bound⟩ := certify_all L.names (localPrint L P u) (localDelivers L P u c)
  apply u.withReaders (Ctx.start m.O)
  intro Γ _ _ σ x hx _ hr
  obtain ⟨R,r,k⟩ := done.kit hw h hd hr
  exact ⟨Γ,σ,x,q,R,hx,g,bound,done.certificates,r,k⟩
end Replay

namespace Ordinary
/-- Every internally accepted word can be replayed with linear bit length.
This includes words and individual lines of nonstandard length. -/
theorem linear (A : Fm) : ∃ n, Linear A n := by
  obtain ⟨W,hw,⟨L⟩,⟨g⟩,⟨c⟩⟩ := Axiom.library
  obtain ⟨P⟩ := Node.Projection.Tool.make hw L.projection
  let d := max A.len (max 8 Padded.fixedDepth)
  exact Padded.linear g hw (Nat.le_max_left ..)
    (Replay.supply A d (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) hw L P c)

theorem polynomial (A : Fm) :
    ∃ d, T0.Proves (UniformB.replaySentence checker A d) := by
  obtain ⟨n,h⟩ := linear A
  exact ⟨2*n,polynomial_of_linear h⟩

theorem d3 (A : Fm) :
    T0.Proves (imp (boxed A) (boxed (boxed A))) :=
  Polynomial.d3 polynomial A

theorem sit : T0.Proves (imp consistency (neg (boxed consistency))) :=
  Polynomial.sit polynomial

theorem checked : ∃ p, FragPositive.checkCode 0 p (code goal) = true :=
  Polynomial.checked polynomial

theorem independent_Con : ¬T0.Proves consistency ∧ ¬T0.Proves (neg consistency) :=
  Polynomial.independent_Con polynomial

theorem con_iff_G : T0.Proves (iff consistency fixed) :=
  Polynomial.con_iff_G polynomial

theorem functional_sit {D : Type} {R : Ops D} (H : R.Models 0) :
    ∀ σ, R.sat σ implementation.sentence :=
  Polynomial.functional_sit polynomial H

theorem uniform_replay (A : Fm) :
    ∃ d,
      T0.Proves (UniformB.replaySentence checker A d) ∧
      (implementation.matrix A d).bounded = true ∧
      (∀ {D : Type} {R : Ops D}, R.Models 0 →
        ∀ σ, R.sat σ (.all 3 (implementation.matrix A d))) ∧
      (∀ {D : Type} {R : Ops D} (H : R.Models 0) (σ : Val D) (p : D),
        implementation.Prf H σ p A →
        ∃ q, R.le q (FragModal.power H.ring (H.ring.addFn p (H.ring.emb 2)) d) ∧
          implementation.Prf H σ q (boxed A)) ∧
      (∀ p, FragPositive.checkCode 0 p (code A) = true →
        ∃ q ≤ (p+2)^d, FragPositive.checkCode 0 q (code (boxed A)) = true) :=
  Polynomial.uniform_replay polynomial A

/-- The same conclusion for any formula implementing this word algorithm
on all inputs in all the level-zero models. -/
theorem invariant {t : Graph.Test} (ht : Exact Syntax.proof t.check) :
    (∀ A, ∃ e, T0.Proves (UniformB.replaySentence t A e)) ∧
    (∀ A, T0.Proves (imp (box t A) (box t (box t A)))) ∧
    T0.Proves (imp (Con t) (neg (box t (Con t)))) :=
  Polynomial.invariant polynomial ht

end Ordinary
end
end SIT.Sharp

namespace SIT
open Sharp.Ordinary

/-- The original MSP Hilbert presentation with sharp successor induction. -/
theorem T01_MSP_proves_SIT :
    (FragPositive.T 0).Proves (Form.imp consistency (Form.neg (boxed consistency))) :=
  sit

end SIT
