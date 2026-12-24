import SIT.FragModalAt
import SIT.FragGuardedConcrete
import SIT.FragPresentation

/-!
# Own-theory modal laws for the guarded presentation

The output calculus, input checker, diagonal sentence and proof templates
all use the same level and the same guarded induction test. The hypothesis
Reads requires a single relational formula across all models. The
first-level definitions available separately inside each model suffice
for the actual construction inductions. They are not used as a replacement
for that uniformity hypothesis.
-/
namespace SIT.FragPresentation.Modal
open FragBuss FragModal FragModal.Replay Graph Fixed Form Words Semantics
open FragCheck.GuardBridge

variable {L A U : Fm} {i : Nat} {t : Test} {hL : Clean L} {hi : 1 ≤ i}

/-- One formula reading the concrete ordinary stream checker. -/
def Reads (hL : Clean L) (hi : 1 ≤ i) (t : Test) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) (hl : Means R L),
    Reading H hi t (labels H hi hL hl)

/-- Local construction and matching obligations on the given input.
Both induction predicates and their admissibility are already proved. -/
def Data (hL : Clean L) (hi : 1 ≤ i) (P : Plan) (kit : List (Rule (pos hL.wf hi)))
    (A U : Fm) :=
  ∀ {D : Type} {R : Ops D} (H : R.Models i) (hl : Means R L) (p : H.ring.Word),
    (stream H hi).accept (labels H hi hL hl) p (H.ring.word (word A)) →
    Instances P kit H hi (tests H hi hL hl) A U p

theorem prove (hL : Clean L) (hw : A.WF)
    (v : ∀ {D : Type} {R : Ops D}, R.Models i → Means R L → R.graphs.Valid A) :
    (theory L hL.wf i).Proves A := by
  apply (proves_iff _ hw).mpr
  intro m
  obtain ⟨R,H,e,hl⟩ := expand_full hL m
  rw [← e]
  exact v H hl

theorem d1 (reads : Reads hL hi t) (ha : (theory L hL.wf i).Proves A) :
    (theory L hL.wf i).Proves ((withChecker t).box A) := by
  apply prove hL ((withChecker t).wellFormed.box A).1
  intro D R H hl
  exact (reads H hl).d1 ((closed H hi hL hl).toCorrect.labels (pos hL.wf hi)) ha

theorem d2 (reads : Reads hL hi t) (A B : Fm) :
    (theory L hL.wf i).Proves (imp ((withChecker t).box (imp A B))
      (imp ((withChecker t).box A) ((withChecker t).box B))) := by
  have wf := (withChecker t).wellFormed
  refine prove hL ⟨(wf.box _).1,(wf.box _).1,(wf.box _).1⟩ ?_
  intro D R H hl
  exact (reads H hl).d2 ((closed H hi hL hl).toCorrect.labels (pos hL.wf hi)) A B

variable {P : Plan} {kit : List (Rule (pos hL.wf hi))}

/-- A single exponent works for all models and all proofs. It depends
only on the plan, the fixed finite library, and the terminal derivation. -/
theorem polynomial (reads : Reads hL hi t) (data : Data hL hi P kit A U)
    (tail : (theory L hL.wf i).Proves (imp U ((withChecker t).box A))) :
    ∃ d, (theory L hL.wf i).Proves (UniformB.replaySentence t A d) := by
  obtain ⟨K,rate⟩ := finite_rate kit P.lineCost P.lineCost
  obtain ⟨d,all⟩ := fixed_poly (pos hL.wf hi) A tail P.budget (K + P.lineCost)
  refine ⟨d,prove hL (UniformB.replaySentence_wf t A d) ?_⟩
  intro D R H hl σ
  apply (sat_replay t H.ring A d σ).mpr
  intro n h
  obtain ⟨p,rfl,src⟩ := ((reads H hl).cert n A).mp h
  have c := closed H hi hL hl
  have ready := (data H hl p src).ready c (labels_def H hi hL hl) src rate
  obtain ⟨q,bq,hq⟩ := all H hi (base H hL hl) (schema H hL hl)
    (c.toCorrect.labels (pos hL.wf hi)) src ready
  exact ⟨q.code,bq,((reads H hl).cert q.code _).mpr ⟨q,rfl,hq⟩⟩

theorem d3 (reads : Reads hL hi t) (data : Data hL hi P kit A U)
    (tail : (theory L hL.wf i).Proves (imp U ((withChecker t).box A))) :
    (theory L hL.wf i).Proves (imp ((withChecker t).box A)
      ((withChecker t).box ((withChecker t).box A))) := by
  obtain ⟨d,pr⟩ := polynomial reads data tail
  have wf := (withChecker t).wellFormed
  refine prove hL ⟨(wf.box _).1,(wf.box _).1⟩ ?_
  intro D R H hl
  exact (reads H hl).d3 (FragCalc.sound (base H hL hl) (schema H hL hl) pr)

theorem sit (reads : Reads hL hi t) (data : Data hL hi P kit (withChecker t).G U)
    (tail : (theory L hL.wf i).Proves (imp U ((withChecker t).box (withChecker t).G))) :
    (theory L hL.wf i).Proves
      (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con))) :=
  sit_of_laws _ t (fun pr => d1 reads pr) (d2 reads) (d3 reads data tail)

theorem checked (reads : Reads hL hi t) (data : Data hL hi P kit (withChecker t).G U)
    (tail : (theory L hL.wf i).Proves (imp U ((withChecker t).box (withChecker t).G))) :
    ∃ p, FragCheck.checkCode (admits L i) (extension L) p (code
      (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con)))) = true :=
  FragCheck.provable_iff_code.mp (sit reads data tail)

end SIT.FragPresentation.Modal
