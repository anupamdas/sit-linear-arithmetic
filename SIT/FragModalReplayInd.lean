import SIT.FragModalReplayScan

/-!
# Discharging the chronological induction in the positive hierarchy

All variables witnessing words are bounded by terms. A negative guard
for a cached implication is an ordinary membership test, independent of
the lift. Hence a one-sided first-level definition of the lift graph is
sufficient. The resulting induction uses the non-strict first level of
the functional language and works at every higher rank by monotonicity.
-/
namespace SIT.FragModal.Replay
open FragBuss Semantics FragDef
variable {D : Type} {R : Ops D} {i : Nat}
    {H : R.Models i} {hi : 1 ≤ i} {Γ : Ctx D}
    {L : Lines.Labels H.ring.Word} {f : H.ring.Word → H.ring.Word}
    {p q r w s : WFn H Γ} {n : Fn Γ} {T : Theory}
    {base : R.graphs.Models T.axioms} {schema : FragCalc.Induction T.allowed R.graphs}
    {pos : T.Positive}

local notation "μ" => Model.ofBuss (T := T) H base schema

private theorem not_or_of_imp_iff {P Q : Prop} : (¬P ∨ Q) ↔ (P → Q) := by
  by_cases h : P <;> simp [h]

theorem covers_sig (scan : Scan H hi) (hl : LabelSig H Γ L) (hf : LiftSig H Γ f)
    (hp : WNum H Γ p) (hr : WNum H Γ r) (hq : WNum H Γ q) :
    Sig R Γ (fun x => Covers (m := μ) pos L f (p x) (r x) (q x)) := by
  refine Sig.and ?_ ?_
  · apply scan.members hr
    intro Δ ρ e a ha
    exact LiftSig.line (hf.lift e) scan (hq.lift e) ha
  · apply scan.members hp
    intro Δ ρ e a ha
    apply scan.members (hp.lift e)
    intro Θ τ g b hb
    have j := e.comp g
    have test := scan.member (hr.lift j) ((hl.impTag.lift j).cat ((ha.lift g).cat hb hi) hi)
    have value := LiftSig.arrow (hf.lift j) (hl.lift j) scan (hq.lift j) (ha.lift g) hb
    exact (test.no.or value).congr fun _ => not_or_of_imp_iff

theorem limit_num (hs : WNum H Γ s) (hr : WNum H Γ r) (C : Nat) :
    Num R Γ (fun x => limit (m := μ) C (s x) (r x)) :=
  hs.scale.rmul H (hr.scale.power H C)

theorem stage_sig (scan : Scan H hi) (hl : LabelSig H Γ L) (hf : LiftSig H Γ f)
    (hp : WNum H Γ p) (hs : WNum H Γ s) (hr : WNum H Γ r) (hn : Num R Γ n) (C : Nat) :
    Sig R Γ (fun x => Stage (m := μ) pos L f C (p x) (s x) (r x) (n x)) := by
  unfold Stage
  apply hr.scale.exWord H hi
  intro Δ ρ e w hw
  refine (scan.pref hw (hr.lift e)).and ((scan.breakAt hw).and ?_)
  refine (((hw.eq (hr.lift e)).or ((hn.lift e).le hw.scale)).yes).and ?_
  have d := limit_num (base := base) (schema := schema) (hs.lift e) (hr.lift e) C
  apply d.exWord H hi
  intro Θ τ g q hq
  have j := e.comp g
  have cost := limit_num (base := base) (schema := schema) (hs.lift j) (hw.lift g) C
  exact (scan.pref (hs.lift j) hq).and (((hl.lift j).good scan hq).and
    ((covers_sig (base := base) (schema := schema) (pos := pos)
      scan (hl.lift j) (hf.lift j) (hp.lift j) (hw.lift g) hq).and (hq.scale.le cost).yes))

theorem stage_induct_params (scan : Scan H hi) (hl : LabelSig H Γ L) (hf : LiftSig H Γ f)
    {σ : Val D} {x : Γ.X} (hx : Γ.sat σ x)
    {p s r : H.ring.Word} (hp : WNum H Γ (fun _ => p)) (hs : WNum H Γ (fun _ => s))
    (hr : WNum H Γ (fun _ => r)) (C : Nat) :
    Induct μ (Stage (m := μ) pos L f C p s r) := by
  intro start step
  exact FragDef.induct H hi (F := fun _ d => Stage (m := μ) pos L f C p s r d) hx
    (stage_sig (base := base) (schema := schema) (pos := pos) scan (hl.lift Γ.ext) (hf.lift Γ.ext)
      (hp.lift Γ.ext) (hs.lift Γ.ext) (hr.lift Γ.ext) (Num.last R Γ) C)
    (start _ rfl) (fun i h => step i _ rfl h)

theorem stage_induct (scan : Scan H hi) (hl : LabelSig H Γ L) (hf : LiftSig H Γ f)
    {σ : Val D} {x : Γ.X} (hx : Γ.sat σ x)
    (p s r : H.ring.Word) (C : Nat) :
    Induct μ (Stage (m := μ) pos L f C p s r) := by
  apply Ctx.withWord (H := H) hx p
  intro Δ ρ e τ y hy hp
  apply Ctx.withWord (H := H) hy s
  intro Θ υ g ν z hz hs
  apply Ctx.withWord (H := H) hz r
  intro Ξ ψ j κ a ha hr
  have k := e.comp (g.comp j)
  exact stage_induct_params scan (hl.lift k) (hf.lift k) ha
    (hp.lift (g.comp j)) (hs.lift j) hr C

end SIT.FragModal.Replay
