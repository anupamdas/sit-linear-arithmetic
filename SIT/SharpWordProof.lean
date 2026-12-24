import SIT.SharpWordMatcher
import SIT.SharpCountedCuts

/-!
# Sharp test for an ordinary proof interval with the count tapes fixed

The formula uses the original axiom matcher. Its quantifiers over
formula and name slots reduce to cuts because every successful branch
prints every bound slot.
-/
namespace SIT.Sharp.Matcher
open Semantics FragDef
open FragCheck.Pattern (guarded all_guarded Occurs test)
open ModelSchema (Kind Expr Query extend axioms)
variable {m : World} {Γ : Ctx m.D} {p a : WFn m.h Γ} {G : Exam} {E : Family}

theorem LocalTests.run_def (h : LocalTests G) (ha : Counted m Γ a)
    {ρ : Γ.X → Nat → m.R.Word} (hρ : ∀ j, WordDef m Γ (fun x => ρ x j))
    (q : Query) (g : guarded q = true) :
    Pred m.O Γ (fun x => run (G m) (a x) (ρ x) q) := by
  induction q generalizing Γ with
  | bind k q ih =>
    rw [guarded,Bool.and_eq_true] at g
    refine (ha.factor (P := fun x w => test (G m) k w ∧ run (G m) (a x) (extend (ρ x) w) q)
      ?_).congr fun x => (bind_occurs g.1).symm
    intro Δ r e w hw
    apply (h.kind k hw).and
    apply ih (ha.lift e) (ρ := fun y => extend (ρ (r y)) (w y)) _ g.2
    intro j
    cases j with
    | zero => exact hw.toWordDef
    | succ j => exact (hρ j).lift e
  | either p q ip iq =>
    rw [guarded,Bool.and_eq_true] at g
    exact (ip ha hρ g.1).or (iq ha hρ g.2)
  | both p q ip iq =>
    rw [guarded,Bool.and_eq_true] at g
    exact (ip ha hρ g.1).and (iq ha hρ g.2)
  | different i j => exact ((hρ i).eq (hρ j)).neg
  | matchWord e => exact ha.toWordDef.matchExpr hρ e
  | basic => exact ha.toWordDef.base T0.axioms

theorem LocalTests.labels_def (h : LocalTests G) : LocalDefined (labels G) := by
  refine ⟨h.form,?_,h.name,fun m Γ => WordDef.word m Γ [.imp],fun m Γ => WordDef.word m Γ [.all]⟩
  intro m Γ w hw
  exact h.run_def hw (ρ := fun _ _ => m.R.word []) (fun _ => WordDef.word m Γ []) axioms all_guarded

private theorem member_part {W : Type} {s : Lines.Stream W} {u p : W}
    (h : s.member p u) : Occurs s u p := by
  obtain ⟨r,_,_,v,rfl⟩ := h
  exact ⟨r,s.cat s.sep v,by rw [s.assoc,s.assoc]⟩

theorem LocalDefined.mp (h : LocalDefined E) (hp : WordDef m Γ p) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => ∃ u, m.stream.member (p x) u ∧
      m.stream.member (p x) ((E m).impTag ⋄ u ⋄ a x)) := by
  refine (hp.factor (P := fun x u => m.stream.member (p x) u ∧
    m.stream.member (p x) ((E m).impTag ⋄ u ⋄ a x)) ?_).congr ?_
  · intro Δ r e u hu
    exact ((hp.lift e).member hu).and
      ((hp.lift e).member ((h.impTag m Δ).cat (hu.cat (ha.lift e))))
  · intro x
    exact ⟨fun ⟨u,_,g⟩ => ⟨u,g⟩,fun ⟨u,g,k⟩ => ⟨u,member_part g,g,k⟩⟩

theorem LocalDefined.gen (h : LocalDefined E) (hp : WordDef m Γ p) (ha : Counted m Γ a) :
    Pred m.O Γ (fun x => ∃ v u, (E m).name v ∧ m.stream.member (p x) u ∧
      a x = (E m).allTag ⋄ v ⋄ u) := by
  refine (ha.subword (G := fun x t v u =>
    t = (E m).allTag ∧ (E m).name v ∧ m.stream.member (p x) u) ?_).congr ?_
  · intro Δ r e t v u ht hv hu
    exact (ht.toWordDef.eq (h.allTag m Δ)).and
      ((h.name hv).and ((hp.lift e).member hu.toWordDef))
  · intro x
    constructor
    · rintro ⟨_,v,u,g,rfl,hv,hu⟩
      exact ⟨v,u,hv,hu,g.trans (m.stream.assoc _ _ _)⟩
    · rintro ⟨v,u,hv,hu,g⟩
      exact ⟨(E m).allTag,v,u,g.trans (m.stream.assoc _ _ _).symm,rfl,hv,hu⟩

theorem LocalDefined.ok (h : LocalDefined E) (hp : WordDef m Γ p) (ha : Counted m Γ a) :
    Pred m.O Γ (fun x => m.stream.ok (E m) (p x) (a x)) :=
  (h.form ha).and ((h.ax ha).or ((h.mp hp ha.toWordDef).or (h.gen hp ha)))

theorem LocalDefined.good (h : LocalDefined E) (hp : Counted m Γ p) :
    Pred m.O Γ (fun x => m.stream.good (m.stream.ok (E m)) (p x)) := by
  refine hp.toWordDef.breakAt.and ?_
  apply hp.eachSegment (F := fun _ r a => m.stream.ok (E m) r a)
  intro Δ r _ u a hu ha
  exact h.ok hu.toWordDef ha

theorem LocalDefined.accept (h : LocalDefined E) (hp : Counted m Γ p) (ha : WordDef m Γ a) :
    Pred m.O Γ (fun x => m.stream.accept (E m) (p x) (a x)) := by
  refine (h.good hp).and (ha.clean.and ?_)
  refine (hp.toWordDef.subword (G := fun x r u v =>
    m.stream.breakAt r ∧ u = a x ∧ v = m.stream.sep) ?_).congr ?_
  · intro Δ r e w u v hw hu hv
    exact hw.breakAt.and ((hu.eq (ha.lift e)).and (hv.eq (WordDef.sep m Δ)))
  · intro x
    constructor
    · rintro ⟨r,_,_,g,hr,rfl,rfl⟩
      exact ⟨r,hr,g⟩
    · rintro ⟨r,hr,g⟩
      exact ⟨r,a x,m.stream.sep,g,hr,rfl,rfl⟩

end SIT.Sharp.Matcher
