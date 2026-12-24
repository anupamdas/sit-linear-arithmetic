import SIT.FragCheckDefCore
import SIT.FragPos
import SIT.FragWordName

/-!
# Two-sided bounded definability of actual Hilbert schemes

The earlier proof that every binder is printed justifies a uniform
search over contiguous factors of the candidate. The result uses only
two-sided tests for variables, formulas and the permitted matrices.
It requires no agreement hypotheses about standard inputs.
-/

namespace SIT.FragDef
open FragBuss Semantics Words FragCheck.Pattern
open ModelSchema (Kind Expr Query extend axioms)

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
  {Γ : Ctx D} {w : WFn H Γ} {g : Syntax H.toGraphModel}

theorem WNum.factor (hw : WNum H Γ w) (hi : 1 ≤ i) {F : Γ.X → H.ring.Word → Prop}
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
      WNum H Δ a → Both R Δ (fun x => F (r x) (a x))) :
    Both R Γ (fun x => ∃ a, Occurs (H.toGraphModel.stream (positive hi)) a (w x) ∧ F x a) := by
  refine (hw.subword hi (G := fun x _ a _ => F x a)
    (fun {_ _} e {_ _ _} _ ha _ => hf e ha)).congr ?_
  intro x
  constructor
  · rintro ⟨l,a,r,he,hf⟩
    exact ⟨a,⟨l,r,he.trans (FragWord.Word.cat_assoc (H.ind.weak hi).laws _ _ _)⟩,hf⟩
  · rintro ⟨a,⟨l,r,he⟩,hf⟩
    exact ⟨l,a,r,he.trans (FragWord.Word.cat_assoc (H.ind.weak hi).laws _ _ _).symm,hf⟩

theorem Delta.run (hi : 1 ≤ i)
    (form : Delta H g.form) (name : Delta H g.name) (matrix : Delta H g.matrix)
    (hw : WNum H Γ w)
    {ρ : Γ.X → Nat → H.ring.Word} (hρ : ∀ j, WNum H Γ (fun x => ρ x j))
    {q : Query} (hq : guarded q = true) :
    Both R Γ (fun x => FragCheck.Pattern.run (positive hi) g (w x) (ρ x) q) := by
  induction q generalizing Γ with
  | bind k p ih =>
    rw [guarded,Bool.and_eq_true] at hq
    refine Both.congr ?_ (fun x => (bind_occurs (positive hi)
      (g := g) (w := w x) (ρ := ρ x) (k := k) hq.1).symm)
    apply hw.factor hi
    intro Δ r e a ha
    refine (Delta.kind (g := g) form name matrix k ha).and ?_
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
  | matchWord e => exact (WNum.expr hi hρ e).eq hw
  | different u v => exact ((hρ u).eq (hρ v)).neg
  | basic => exact hw.base (graphFragment i).axioms

theorem Delta.ax (hi : 1 ≤ i)
    (form : Delta H g.form) (name : Delta H g.name) (matrix : Delta H g.matrix) :
    Delta H (g.ax (positive hi)) := by
  intro Γ w hw
  exact Delta.run (g := g) hi form name matrix hw
    (ρ := fun _ _ => H.ring.word []) (fun _ => WNum.word H Γ []) all_guarded

theorem Delta.labels (hi : 1 ≤ i) (Γ : Ctx D)
    (form : Delta H g.form) (name : Delta H g.name) (matrix : Delta H g.matrix) :
    LabelBoth H Γ (g.labels (positive hi)) :=
  ⟨WNum.word H Γ [.imp],WNum.word H Γ [.all],
    fun _ => form,fun _ => Delta.ax (g := g) hi form name matrix,fun _ => name⟩

theorem Delta.isName (H : R.Models i) : Delta H (fun w => w.isName) := by
  intro Γ w hw
  exact (hw.raw.rmul H (Num.emb H Γ 16)).eq hw.scale

end SIT.FragDef
