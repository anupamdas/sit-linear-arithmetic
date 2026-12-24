import SIT.FragCheckStream
import SIT.FragModalPipeline

/-!
# Guarded theories and ordinary axiom templates

The finite matcher is independent of which syntactic test admits an
induction matrix. This version works with a model of an arbitrary
relational presentation, together with its functional expansion.
Each model may supply nonstandard formula, variable and matrix tests.
There is no dependence on their standard anchors here.
-/
namespace SIT.FragDef
open FragBuss Semantics Words FragCheck.Pattern FragModal FragModal.Replay
open ModelSchema (Kind Expr Query extend axioms)

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
    {Γ : Ctx D} {w : WFn H Γ} {T : Theory}
    {base : R.graphs.Models T.axioms} {schema : FragCalc.Induction T.allowed R.graphs}
    {g : Syntax (Model.ofBuss (T := T) H base schema)}

theorem WNum.exprWith (pos : T.Positive) (hi : 1 ≤ i) {ρ : Γ.X → Nat → H.ring.Word}
    (hρ : ∀ j, WNum H Γ (fun x => ρ x j)) (e : Expr) :
    WNum H Γ (fun x => FragCheck.Pattern.expr pos (Model.ofBuss (T := T) H base schema) (ρ x) e) := by
  induction e with
  | arg j => exact hρ j
  | lit ts => exact .word H Γ ts
  | tag d e ih => exact (WNum.word H Γ [d]).cat ih hi
  | cat e f he hf => exact he.cat hf hi

theorem Delta.kindWith (form : Delta H g.form) (name : Delta H g.name)
    (matrix : Delta H g.matrix) (k : Kind) : Delta H (test g k) := by
  cases k with
  | name => exact name
  | form => exact form
  | matrix => exact matrix

theorem Delta.runWith (pos : T.Positive) (hi : 1 ≤ i)
    (form : Delta H g.form) (name : Delta H g.name) (matrix : Delta H g.matrix)
    (hw : WNum H Γ w)
    {ρ : Γ.X → Nat → H.ring.Word} (hρ : ∀ j, WNum H Γ (fun x => ρ x j))
    {q : Query} (hq : guarded q = true) :
    Both R Γ (fun x => FragCheck.Pattern.run pos g (w x) (ρ x) q) := by
  induction q generalizing Γ with
  | bind k p ih =>
    rw [guarded,Bool.and_eq_true] at hq
    refine Both.congr ?_ (fun x => (bind_occurs pos
      (g := g) (w := w x) (ρ := ρ x) (k := k) hq.1).symm)
    apply hw.factor hi
    intro Δ r e a ha
    refine (Delta.kindWith (g := g) form name matrix k ha).and ?_
    apply ih (hw.lift e) _ hq.2
    intro j
    cases j with
    | zero => exact ha
    | succ j => exact (hρ j).lift e
  | either p q ip iq =>
    rw [guarded,Bool.and_eq_true] at hq
    exact (ip hw hρ hq.1).or (iq hw hρ hq.2)
  | both p q ip iq =>
    rw [guarded,Bool.and_eq_true] at hq
    exact (ip hw hρ hq.1).and (iq hw hρ hq.2)
  | matchWord e => exact (WNum.exprWith (base := base) (schema := schema) pos hi hρ e).eq hw
  | different u v => exact ((hρ u).eq (hρ v)).neg
  | basic => exact hw.base T.axioms

theorem Delta.axWith (pos : T.Positive) (hi : 1 ≤ i)
    (form : Delta H g.form) (name : Delta H g.name) (matrix : Delta H g.matrix) :
    Delta H (g.ax pos) := by
  intro Γ w hw
  exact Delta.runWith (g := g) pos hi form name matrix hw
    (ρ := fun _ _ => H.ring.word []) (fun _ => WNum.word H Γ []) all_guarded

theorem Delta.labelsWith (pos : T.Positive) (hi : 1 ≤ i) (Γ : Ctx D)
    (form : Delta H g.form) (name : Delta H g.name) (matrix : Delta H g.matrix) :
    LabelBoth H Γ (g.labels pos) :=
  ⟨WNum.word H Γ [.imp],WNum.word H Γ [.all],
    fun _ => form,fun _ => Delta.axWith (g := g) pos hi form name matrix,fun _ => name⟩

theorem sig_kindWith (form : TestSig H Γ g.form) (name : TestSig H Γ g.name)
    (matrix : TestSig H Γ g.matrix) (k : Kind) : TestSig H Γ (test g k) := by
  cases k with
  | name => exact name
  | form => exact form
  | matrix => exact matrix

theorem sig_runWith (pos : T.Positive) (hi : 1 ≤ i)
    (form : TestSig H Γ g.form) (name : TestSig H Γ g.name) (matrix : TestSig H Γ g.matrix)
    {Δ : Ctx D} {r : Δ.X → Γ.X} (e : Ext Δ Γ r)
    {w : WFn H Δ} (hw : WNum H Δ w)
    {ρ : Δ.X → Nat → H.ring.Word} (hρ : ∀ j, WNum H Δ (fun x => ρ x j))
    (q : Query) :
    Sig R Δ (fun x => run pos g (w x) (ρ x) q) := by
  induction q generalizing Δ with
  | bind k p ih =>
    refine (hw.code.exWord H hi (F := fun x a => R.le a.code (w x).code ∧
      test g k a ∧ run pos g (w x) (extend (ρ x) a) p) ?_).congr ?_
    · intro Θ s f a ha
      refine (ha.code.le (hw.lift f).code).yes.and
        ((sig_kindWith (g := g) form name matrix k (e.comp f) ha).and ?_)
      apply ih (e.comp f) (hw.lift f)
      intro j
      cases j with
      | zero => exact ha
      | succ j => exact (hρ j).lift f
    · intro x
      rw [run]
      constructor
      · rintro ⟨a,_,h⟩
        exact ⟨a,h⟩
      · rintro ⟨a,h,k,t⟩
        exact ⟨a,H.ring.trans a.scale_le_code h,h,k,t⟩
  | either p q ip iq => exact (ip e hw hρ).or (iq e hw hρ)
  | both p q ip iq => exact (ip e hw hρ).and (iq e hw hρ)
  | matchWord t => exact ((WNum.exprWith (base := base) (schema := schema) pos hi hρ t).eq hw).yes
  | different u v => exact ((hρ u).eq (hρ v)).no
  | basic => exact (hw.base T.axioms).yes

theorem sig_labelsWith (pos : T.Positive) (hi : 1 ≤ i)
    (form : TestSig H Γ g.form) (name : TestSig H Γ g.name) (matrix : TestSig H Γ g.matrix) :
    LabelSig H Γ (g.labels pos) := by
  refine ⟨WNum.word H Γ [.imp],WNum.word H Γ [.all],form,?_,name⟩
  intro Δ r e w hw
  exact sig_runWith (g := g) pos hi form name matrix e hw
    (ρ := fun _ _ => H.ring.word []) (fun _ => WNum.word H Δ []) axioms

end SIT.FragDef
