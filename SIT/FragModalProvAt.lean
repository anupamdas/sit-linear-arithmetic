import SIT.FragPositive
import SIT.FragModalTransfer
import SIT.FragModalTail

/-!
# Provability of arbitrary words for each concrete positive level

These closure rules apply to nonstandard formulas and proof streams.
The auxiliary completeness rule uses functional models, while the proof
it returns is for precisely the original relational presentation.
-/
namespace SIT.FragPositive
open FragBuss FragModal FragModal.Replay FragDef FragPresentation Semantics Form
open FragCheck.GuardBridge FragCheck.Concrete
open FragScan.Grammar (tallies)
noncomputable section

variable {D : Type} {R : Ops D} {i : Nat}

theorem complete_aux {P : Type} [Aux.Index P] {A : Form P} (hw : A.WF)
    (sem : ∀ {D : Type} {R : Ops D}, R.Models i → ∀ (U : P → D → Prop) (σ : Val D),
      Aux.sat R.graphs U σ A) : FragCalc.Provable (T i).allowed (T i).axioms A := by
  refine FragCalc.complete_aux (T i).wf hw ?_
  intro D nd M hm ind
  obtain ⟨R,H,e,_⟩ := expand_full (i := i) FragU.cleanLength
    (Model.ofModels (T := T i) M hm ind)
  change R.graphs = M at e
  rw [← e]
  exact sem H

abbrev words (H : R.Models i) (hi : 1 ≤ i) := FragCheck.Concrete.model H hi
abbrev table (H : R.Models i) (hi : 1 ≤ i) := labels H hi FragU.cleanLength (length_meaning H hi)

def Proves (H : R.Models i) (hi : 1 ≤ i) (a : H.ring.Word) :=
  ∃ p, (stream H hi).accept (table H hi) p a

theorem sat_provAt (H : R.Models i) (hi : 1 ≤ i) (σ : Val D) :
    R.graphs.sat σ (UniformB.provAt (checker i)) ↔
      ∃ b : H.ring.Word, b.code = σ 0 ∧ Proves H hi b := by
  have h := reads hi H (length_meaning H hi)
  unfold Replay.Reading at h
  simp only [UniformB.provAt,Str.sat,Form.eq,Str.atomic,Str.sat_ex,set_self,
    set_other (by decide : 0 ≠ 2),h,set_other (by decide : 2 ≠ 3)]
  constructor
  · intro test
    obtain ⟨_,w,b,_,hb,hw⟩ := test _ rfl
    exact ⟨b,hb,w,hw⟩
  · rintro ⟨b,hb,w,hw⟩ _ rfl
    exact ⟨w.code,w,b,rfl,hb,hw⟩

namespace Proves
variable {H : R.Models i} {hi : 1 ≤ i} {a b v : H.ring.Word}

theorem form (ha : Proves H hi a) : tallies.form (words H hi) a := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨r,hr⟩ := (stream H hi).accept_member (table H hi) hp
  exact (hp.1.2 r a hr).1

theorem ax (hf : tallies.form (words H hi) a) (h : (table H hi).ax a) : Proves H hi a :=
  ⟨_,(stream H hi).accept_ax _ hf hf.1.1.clean h⟩

theorem gen (ha : Proves H hi a) (hv : v.isName) :
    Proves H hi ((stream H hi).cat (H.ring.word [.all]) ((stream H hi).cat v a)) := by
  have hf := tallies.form_all (m := words H hi) (a := v) (b := a) hv ha.form
  obtain ⟨p,hp⟩ := ha
  exact ⟨_,(stream H hi).accept_gen (table H hi) (v := v) hp hv hf hf.1.1.clean rfl⟩

theorem mp (major : Proves H hi
    ((stream H hi).cat (H.ring.word [.imp]) ((stream H hi).cat a b)))
    (ha : Proves H hi a) (hf : tallies.form (words H hi) b) : Proves H hi b := by
  obtain ⟨p,hp⟩ := major
  obtain ⟨q,hq⟩ := ha
  exact ⟨_,(stream H hi).accept_mp (table H hi) hp hq hf hf.1.1.clean⟩

end Proves
end
end SIT.FragPositive
