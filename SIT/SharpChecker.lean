import SIT.SharpPattern

/-!
# Uniform functional and relational proof predicates

Both formulas use the ordinary proof lines, the original matcher for
axiom instances and the two original rules.  The only inputs to the
construction are bounded definitions for the syntax predicates.
-/
namespace SIT.Sharp
noncomputable section
namespace Uniform
open Semantics FragBuss FragCheck.Pattern
open ModelSchema (Kind Expr Query extend axioms)

variable {Γ : Ctx} {w : WFn Γ}

theorem WNum.expr {ρ : ∀ m : World, Γ.X m → Nat → m.R.Word}
    (hρ : ∀ j, WNum Γ (fun m x => ρ m x j)) (e : Expr) :
    WNum Γ (fun m x => Matcher.expr m (ρ m x) e) := by
  induction e with
  | arg j => exact hρ j
  | lit ts => exact .word Γ ts
  | tag d e ih => exact (WNum.word Γ [d]).cat ih
  | cat e f he hf => exact he.cat hf

theorem WNum.base (hw : WNum Γ w) (b : List Fm) :
    Pred Γ (fun m x => ∃ A ∈ b, m.R.word (Words.word A) = w m x) := by
  induction b with
  | nil => exact (hw.eq hw).neg.congr (fun _ _ => by simp)
  | cons a b ih =>
    refine (((WNum.word Γ (Words.word a)).eq hw).or ih).congr ?_
    intro m x
    simp


end Uniform

namespace Matcher
open Uniform FragBuss
open FragCheck.Pattern (test Occurs)
open ModelSchema (Kind Expr Query extend axioms)
variable {Γ : Ctx} {p a : WFn Γ} {G : Exam} {E : Family}

def Definable (f : ∀ m : World, m.R.Word → Prop) :=
  ∀ {Γ : Ctx} {w : WFn Γ}, WNum Γ w → Uniform.Pred Γ (fun m x => f m (w m x))

structure Tests (G : Exam) : Prop where
  form : Definable (fun m => (G m).form)
  name : Definable (fun m => (G m).name)
  matrix : Definable (fun m => (G m).matrix)

theorem Tests.kind (h : Tests G) (k : Kind) :
    Definable (fun m => test (G m) k) := by
  cases k
  · exact h.name
  · exact h.form
  · exact h.matrix

theorem Tests.run_def (h : Tests G) (ha : WNum Γ a)
    {ρ : ∀ m : World, Γ.X m → Nat → m.R.Word}
    (hρ : ∀ j, WNum Γ (fun m x => ρ m x j)) (q : Query) :
    Uniform.Pred Γ (fun m x => run (G m) (a m x) (ρ m x) q) := by
  induction q generalizing Γ with
  | bind k q ih =>
    refine (ha.code.exWord (F := fun m x w => m.M.le w.code (a m x).code ∧
      test (G m) k w ∧ run (G m) (a m x) (extend (ρ m x) w) q) ?_).congr ?_
    · intro Δ r e w hw
      refine (hw.code.le (ha.lift e).code).and ((h.kind k hw).and ?_)
      apply ih (ha.lift e)
      intro j
      cases j with
      | zero => exact hw
      | succ j => exact (hρ j).lift e
    · intro m x
      rw [run]
      constructor
      · exact fun ⟨w,_,g⟩ => ⟨w,g⟩
      · exact fun ⟨w,g,t⟩ => ⟨w,m.R.trans w.scale_le_code g,g,t⟩
  | either p q ip iq => exact (ip ha hρ).or (iq ha hρ)
  | both p q ip iq => exact (ip ha hρ).and (iq ha hρ)
  | different i j => exact ((hρ i).eq (hρ j)).neg
  | matchWord e => exact (WNum.expr hρ e).eq ha
  | basic => exact ha.base T0.axioms

structure Defined (E : Family) : Prop where
  form : Definable (fun m => (E m).form)
  ax : Definable (fun m => (E m).ax)
  name : Definable (fun m => (E m).name)
  impTag : ∀ Γ, WNum Γ (fun m _ => (E m).impTag)
  allTag : ∀ Γ, WNum Γ (fun m _ => (E m).allTag)

theorem Tests.labels_def (h : Tests G) : Defined (labels G) := by
  refine ⟨h.form,?_,h.name,fun Γ => WNum.word Γ [.imp],fun Γ => WNum.word Γ [.all]⟩
  intro Γ w hw
  exact h.run_def hw (ρ := fun m _ _ => m.R.word []) (fun _ => WNum.word Γ []) axioms

private theorem member_occurs {W : Type} {s : Lines.Stream W} {u p : W}
    (h : s.member p u) : Occurs s u p := by
  obtain ⟨r,_,_,v,rfl⟩ := h
  exact ⟨r,s.cat s.sep v,by rw [s.assoc,s.assoc]⟩

theorem Defined.mp (h : Defined E) (hp : WNum Γ p) (ha : WNum Γ a) :
    Uniform.Pred Γ (fun m x => ∃ u, m.stream.member (p m x) u ∧
      m.stream.member (p m x) (m.stream.cat (E m).impTag (m.stream.cat u (a m x)))) := by
  refine (hp.factor (F := fun m x u => m.stream.member (p m x) u ∧
    m.stream.member (p m x) (m.stream.cat (E m).impTag (m.stream.cat u (a m x)))) ?_).congr ?_
  · intro Δ r e u hu
    exact ((hp.lift e).member hu).and
      ((hp.lift e).member ((h.impTag Δ).cat (hu.cat (ha.lift e))))
  · intro m x
    exact ⟨fun ⟨u,_,g⟩ => ⟨u,g⟩,fun ⟨u,g,k⟩ => ⟨u,member_occurs g,g,k⟩⟩

theorem Defined.gen (h : Defined E) (hp : WNum Γ p) (ha : WNum Γ a) :
    Uniform.Pred Γ (fun m x => ∃ v u, (E m).name v ∧ m.stream.member (p m x) u ∧
      a m x = m.stream.cat (E m).allTag (m.stream.cat v u)) := by
  refine (ha.subword (G := fun m x t v u =>
    t = (E m).allTag ∧ (E m).name v ∧ m.stream.member (p m x) u) ?_).congr ?_
  · intro Δ r e t v u ht hv hu
    exact (ht.eq (h.allTag Δ)).and ((h.name hv).and ((hp.lift e).member hu))
  · intro m x
    constructor
    · rintro ⟨_,v,u,g,rfl,hv,hu⟩
      exact ⟨v,u,hv,hu,g.trans (m.stream.assoc _ _ _)⟩
    · rintro ⟨v,u,hv,hu,g⟩
      exact ⟨(E m).allTag,v,u,g.trans (m.stream.assoc _ _ _).symm,rfl,hv,hu⟩

theorem Defined.ok (h : Defined E) (hp : WNum Γ p) (ha : WNum Γ a) :
    Uniform.Pred Γ (fun m x => m.stream.ok (E m) (p m x) (a m x)) :=
  (h.form ha).and ((h.ax ha).or ((h.mp hp ha).or (h.gen hp ha)))

theorem Defined.good (h : Defined E) (hp : WNum Γ p) :
    Uniform.Pred Γ (fun m x => m.stream.good (m.stream.ok (E m)) (p m x)) := by
  refine hp.breakAt.and ?_
  apply hp.eachSegment (F := fun m _ r a => m.stream.ok (E m) r a)
  intro Δ r _ u a hu ha
  exact h.ok hu ha

theorem Defined.accept (h : Defined E) (hp : WNum Γ p) (ha : WNum Γ a) :
    Uniform.Pred Γ (fun m x => m.stream.accept (E m) (p m x) (a m x)) := by
  refine (h.good hp).and (ha.clean.and ?_)
  refine (hp.subword (G := fun m x r u v =>
    m.stream.breakAt r ∧ u = a m x ∧ v = m.stream.sep) ?_).congr ?_
  · intro Δ r e w u v hw hu hv
    exact hw.breakAt.and ((hu.eq (ha.lift e)).and (hv.eq (WNum.sep Δ)))
  · intro m x
    constructor
    · rintro ⟨r,_,_,g,hr,rfl,rfl⟩
      exact ⟨r,hr,g⟩
    · rintro ⟨r,hr,g⟩
      exact ⟨r,a m x,m.stream.sep,g,hr,rfl,rfl⟩

theorem Defined.codes (h : Defined E) {n t : Fn Γ} (hn : Uniform.Num Γ n) (ht : Uniform.Num Γ t) :
    Uniform.Pred Γ (fun m x => ordinary E m (n m x) (t m x)) := by
  refine (hn.readWord (F := fun m x u => ∃ v : m.R.Word, v.code = t m x ∧
      m.stream.accept (E m) u v) ?_).congr ?_
  · intro Δ r e u hu
    apply (ht.lift e).readWord (F := fun m x v => m.stream.accept (E m) (u m x) v)
    intro Θ s g v hv
    exact h.accept (hu.lift g) hv
  · intro m x
    exact ⟨fun ⟨u,e,v,k,l⟩ => ⟨u,v,e,k,l⟩,fun ⟨u,v,e,k,l⟩ => ⟨u,e,v,k,l⟩⟩


theorem Tests.representation {G : Exam} (h : Tests G) :
    Nonempty (Representation (ordinary (labels G))) :=
  representable _ (h.labels_def.codes firstInput secondInput)

/-- Every interpretation of the constructed stream relation suffices.
The replay input always refers to that same literal test. -/
theorem sit_of_replay {G : Exam} {t : Graph.Test}
    (ok : ∀ m, Correct (G m)) (ht : Exact (ordinary (labels G)) t.check)
    (replay : ReplayAt (ordinary (labels G)) t (Sharp.G t)) :
    T0.Proves (SITFormula t) :=
  ht.sit (ordinary.standard (agrees G ok)) (ordinary.combine (agrees G ok)) replay

end Matcher
end
end SIT.Sharp
