import SIT.FragFiniteExact
import SIT.FragModalProvAt

/-!
# Countermodels for an own-level SIT failure

There always is a model with an internally accepted proof of G. Its
proof code exceeds every standard numeral. The additional demand that
this model have no internally accepted proof of bottom is exactly the
failure of provability of SIT.
-/
namespace SIT.FragPositive
open FragBuss FragModal FragModal.Replay Semantics Form Words Fixed
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)

theorem model_box (σ : Val D) (A : Fm) :
    R.graphs.sat σ (box i A) ↔ Proves H hi (H.ring.word (word A)) :=
  (reads hi H (length_meaning H hi)).boxed σ A

theorem model_G (σ : Val D) :
    R.graphs.sat σ (G i) ↔ ¬ Proves H hi (H.ring.word (word (G i))) :=
  (sat_fixed H.ring.toStandard (checker i) σ).trans
    (not_congr ((sat_box H.ring.toStandard (checker i) _ σ).symm.trans (model_box H hi σ _)))

theorem model_Con (σ : Val D) :
    R.graphs.sat σ (Con i) ↔ ¬ Proves H hi (H.ring.word (word bot)) :=
  not_congr (model_box H hi σ bot)

theorem G_proof_nonstandard (p : H.ring.Word)
    (hp : (stream H hi).accept (table H hi) p (H.ring.word (word (G i)))) :
    ∀ n : Nat, H.ring.LT (H.ring.emb n) p.code := by
  intro n lt
  obtain ⟨q,_,hq⟩ := H.ring.small _ _ lt
  apply not_G hi
  apply (check_iff _).mpr
  refine ⟨q,(FragCheck.GuardBridge.standard H hi FragU.cleanLength
    (length_meaning H hi) q _).mp ?_⟩
  exact ⟨p,_,hq,H.ring.word_code _,hp⟩

/-- A standard cut cannot suffice to test the D3 and SIT obligations. -/
theorem some_G_proof :
    ∃ (X : Type) (S : Ops X) (h : S.Models i) (p : h.ring.Word),
      (stream h hi).accept (table h hi) p (h.ring.word (word (G i))) ∧
      ∀ n : Nat, h.ring.LT (h.ring.emb n) p.code := by
  apply Classical.byContradiction
  intro bad
  apply not_G hi
  apply (equivalent hi (A := G i) (withChecker (checker i)).wellFormed.fixed.1).mpr
  intro X S h σ
  apply (model_G h hi σ).mpr
  rintro ⟨p,hp⟩
  exact bad ⟨X,S,h,p,hp,G_proof_nonstandard h hi p hp⟩

/-- Exact criterion in terms of the ordinary structural checker in a
single model. No claim is made that this extra condition is satisfiable. -/
theorem sit_failure_iff :
    ¬ (T i).Proves (SITFormula (checker i)) ↔
    ∃ (X : Type) (S : Ops X) (h : S.Models i) (p : h.ring.Word),
      (stream h hi).accept (table h hi) p (h.ring.word (word (G i))) ∧
      (∀ n : Nat, h.ring.LT (h.ring.emb n) p.code) ∧
      ¬ Proves h hi (h.ring.word (word bot)) := by
  have wf := (withChecker (checker i)).wellFormed
  have w : (imp (Con i) (G i)).WF := ⟨(wf.box bot).1,wf.fixed.1⟩
  rw [sit_iff_Con_G hi,equivalent hi w]
  constructor
  · intro fail
    apply Classical.byContradiction
    intro bad
    apply fail
    intro X S h σ hc
    apply (model_G h hi σ).mpr
    rintro ⟨p,hp⟩
    exact bad ⟨X,S,h,p,hp,G_proof_nonstandard h hi p hp,(model_Con h hi σ).mp hc⟩
  · rintro ⟨X,S,h,p,hp,_,n⟩ all
    let σ : Val X := fun _ => S.zero
    exact (model_G h hi σ).mp (all S h σ ((model_Con h hi σ).mpr n)) ⟨p,hp⟩

end SIT.FragPositive
