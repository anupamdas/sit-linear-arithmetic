import SIT.ProofGrammar
import SIT.StringsDef
import SIT.RecRep
import SIT.GrammarDef
import SIT.SchemaDef

/-!
# Defining the proof relation in the relational arithmetic language

The list recognizer, membership test and validity test are represented
in that order. Each recursive test reads a unary predicate only at
smaller indices. Membership keeps the formula code as a fixed parameter.
-/

namespace SIT.Rep
open ProofGrammar StringArithmetic

variable {Γ : Ctx} {p q a : Γ.X → Nat}

theorem Num.lastLine (hp : Num Γ p) (hq : Num Γ q) (ha : Num Γ a) :
    Pred Γ (fun x => Last (p x) (q x) (a x)) :=
  (hq.lt hp).and ((ha.lt hp).and ((Num.formCode ha).and (hp.eq (hq.concat ha.proofEnd))))

theorem Num.listCode (hp : Num Γ p) :
    Pred Γ (fun x => ListCode (p x)) := by
  refine Pred.recognize hp ListCode ListStep list_unroll_iff (by intro i R S; exact list_local) ?_
  intro Δ F hF n hn
  unfold ListStep
  refine Pred.or (hn.eq (Num.const Δ 1)) ?_
  refine Pred.bex hn (p := fun x i => ∃ c ≤ n x, Last (n x) i c ∧ F x i) ?_
  intro Θ r e i hi
  refine Pred.bex (hn.lift e) (p := fun x c => Last (n (r x)) (i x) c ∧ F (r x) (i x)) ?_
  intro Ω s f c hc
  exact ((hn.lift (e.comp f)).lastLine (hi.lift f) hc).and ((hF e hi).lift f)

theorem Num.member (ha : Num Γ a) (hp : Num Γ p) :
    Pred Γ (fun x => Member (a x) (p x)) := by
  refine Pred.recognizeParam hp ha Member MemberStep member_unroll_iff
    (by intro b i R S; exact member_local b) ?_
  intro Δ F hF b n hb hn
  unfold MemberStep
  refine Pred.bex hn (p := fun x i =>
    ∃ c ≤ n x, Last (n x) i c ∧ ListCode i ∧ (b x = c ∨ F x i)) ?_
  intro Θ r e i hi
  refine Pred.bex (hn.lift e) (p := fun x c =>
    Last (n (r x)) (i x) c ∧ ListCode (i x) ∧ (b (r x) = c ∨ F (r x) (i x))) ?_
  intro Ω s f c hc
  have g := e.comp f
  exact ((hn.lift g).lastLine (hi.lift f) hc).and
    ((hi.listCode.lift f).and (((hb.lift g).eq hc).or ((hF e hi).lift f)))

theorem Num.justified (hp : Num Γ p) (hq : Num Γ q) (ha : Num Γ a) :
    Pred Γ (fun x => Justified (p x) (q x) (a x)) := by
  unfold Justified
  refine Pred.or (Num.axCode ha) (Pred.or ?_ ?_)
  · refine Pred.bex hp (p := fun x d =>
      Member d (q x) ∧ ∃ c ≤ p x, c = Combine.impCode d (a x) ∧ Member c (q x)) ?_
    intro Δ r e d hd
    refine Pred.and (hd.member (hq.lift e)) ?_
    refine Pred.bex (hp.lift e) (p := fun x c =>
      c = Combine.impCode (d x) (a (r x)) ∧ Member c (q (r x))) ?_
    intro Θ s f c hc
    have g := e.comp f
    exact (hc.eq ((hd.lift f).impCode (ha.lift g))).and (hc.member (hq.lift g))
  · refine Pred.bex hp (p := fun x v =>
      IsVar v ∧ ∃ d ≤ p x, Member d (q x) ∧ a x = 11 + 16 * Combine.concat v d) ?_
    intro Δ r e v hv
    refine Pred.and hv.isVar ?_
    refine Pred.bex (hp.lift e) (p := fun x d =>
      Member d (q (r x)) ∧ a (r x) = 11 + 16 * Combine.concat (v x) d) ?_
    intro Θ s f d hd
    have g := e.comp f
    exact (hd.member (hq.lift g)).and
      ((ha.lift g).eq ((Num.const Θ 11).add ((Num.const Θ 16).mul ((hv.lift f).concat hd))))

theorem Num.validProof (hp : Num Γ p) :
    Pred Γ (fun x => Valid (p x)) := by
  refine Pred.recognize hp Valid ValidStep valid_unroll_iff (by intro i R S; exact valid_local) ?_
  intro Δ F hF n hn
  unfold ValidStep
  refine Pred.or (hn.eq (Num.const Δ 1)) ?_
  refine Pred.bex hn (p := fun x i =>
    ∃ c ≤ n x, Last (n x) i c ∧ F x i ∧ Justified (n x) i c) ?_
  intro Θ r e i hi
  refine Pred.bex (hn.lift e) (p := fun x c =>
    Last (n (r x)) (i x) c ∧ F (r x) (i x) ∧ Justified (n (r x)) (i x) c) ?_
  intro Ω s f c hc
  have hg := hn.lift (e.comp f)
  exact (hg.lastLine (hi.lift f) hc).and
    (((hF e hi).lift f).and (hg.justified (hi.lift f) hc))

/-- The represented two-argument relation is the same one used by the
numerical Hilbert checker. -/
theorem Num.check (hp : Num Γ p) (ha : Num Γ a) :
    Pred Γ (fun x => Bound.Check Arithmetic.base (p x) (a x)) := by
  refine Pred.congr ?_ (fun x => (check_iff (p x) (a x)).symm)
  refine Pred.bex hp (p := fun x i =>
    Last (p x) i (a x) ∧ Valid i ∧ Justified (p x) i (a x)) ?_
  intro Δ r e i hi
  exact ((hp.lift e).lastLine hi (ha.lift e)).and
    (hi.validProof.and ((hp.lift e).justified hi (ha.lift e)))

end SIT.Rep
