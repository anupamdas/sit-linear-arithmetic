import SIT.FragNodeTruth
import SIT.FragCalcNameNodes

/-!
# Standard proofs of the lifted finite axioms

At any occurrence of a fixed formula, its literal description denotes
exactly its ordinary code. Thus D1 suffices to prove the lifted formula
when the original formula has a standard proof.
-/
namespace SIT.FragPositive.Binary
open Semantics FragBuss FragModal FragModal.Replay FragNode FragNode.Names
open FragLengthGraph FragPresentation Words
noncomputable section

private theorem star_of_box {T : Theory} (expand : Expansion T) {W : List Nat}
    {t : Graph.Test} {B : Fm} (hw : 0 ∉ W) (h : T.Proves ((Fixed.withChecker t).box B)) :
    T.Proves (UniformB.star t (desc W B)) := by
  refine (FragModal.proves_iff _ (UniformB.star_wf t (desc_word hw B).1)).mpr ?_
  intro m σ v hv
  have e := (sat_terminal expand hw B m (set σ 0 v)).mp hv
  have b := (sat_box m.R.toStandard t B σ).mp (FragCalc.sound m.hb m.hi h σ)
  intro z hz
  have eq : z = m.R.emb (code B) := (show z = set σ 0 v 0 from hz).trans e
  subst z
  obtain ⟨p,hp⟩ := b
  apply (m.M.sat_ex _ _ _).mpr
  exact ⟨p,(sat_test t m.M _).mpr hp⟩

variable {W : List Nat} {A B : Fm} {i : Nat} (hi : 1 ≤ i)
include hi

theorem basic_provable (hw : 0 ∉ W) (hb : B ∈ extension lengthF) :
    (T i).Proves (UniformB.star (checker i) (desc W B)) := by
  apply star_of_box (expansion FragU.cleanLength hi) hw
  apply d1 hi
  have h : (T i).Proves B.embed := FragCalc.Provable.ax (.basic B hb)
  rwa [Form.embed_empty] at h

/-- The exponent is chosen before any model or surrounding output proof. -/
theorem fixed_emit (h : (T i).Proves B) :
    ∃ C, ∀ {D : Type} {R : Ops D} (H : R.Models i) {q a : H.ring.Word},
      Good (m := bundle H hi) (hp hi) (table H hi) q →
      Emits (m := bundle H hi) (hp hi) (table H hi) C q a (H.ring.word (word B)) := by
  obtain ⟨C,g⟩ := FragName.Templates.Proof.fixed (hp := hp hi) h
  refine ⟨C,?_⟩
  intro D R H q a hq
  obtain ⟨u,le,ok⟩ := g (bundle H hi) (grammar H hi)
    (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
  have l : R.le (H.ring.emb 16) (FragModal.Replay.weight (bundle H hi) a) :=
    FragWord.Word.right_le_cat_scale (H.ind.weak hi) a (stream H hi).sep
  exact Emits.proof hq ok (H.ring.trans le (power_mono (R := H.ring) l C))

end
end SIT.FragPositive.Binary
