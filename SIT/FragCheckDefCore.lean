import SIT.FragDefFun
import SIT.FragCheckWindows

/-! # Two-sided definitions of finite scheme expressions -/

namespace SIT.FragDef
open FragBuss Semantics Words FragCheck.Pattern
open ModelSchema (Kind Expr)

variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
  {Γ : Ctx D} {w : WFn H Γ}

def Delta (H : R.Models i) (f : H.ring.Word → Prop) : Prop :=
  ∀ {Γ : Ctx D} {w : WFn H Γ}, WNum H Γ w → Both R Γ (fun x => f (w x))

theorem WNum.word (H : R.Models i) (Γ : Ctx D) (ts : List Words.Tok) :
    WNum H Γ (fun _ => H.ring.word ts) :=
  ⟨Num.emb H Γ (Header.scale ts),Num.emb H Γ (Header.raw ts)⟩

theorem WNum.expr (hi : 1 ≤ i) {ρ : Γ.X → Nat → H.ring.Word}
    (hρ : ∀ j, WNum H Γ (fun x => ρ x j)) (e : Expr) :
    WNum H Γ (fun x => FragCheck.Pattern.expr (positive hi) H.toGraphModel (ρ x) e) := by
  induction e with
  | arg j => exact hρ j
  | lit ts => exact .word H Γ ts
  | tag d e ih => exact (WNum.word H Γ [d]).cat ih hi
  | cat e f he hf => exact he.cat hf hi

theorem WNum.base (hw : WNum H Γ w) (b : List Fm) :
    Both R Γ (fun x => ∃ A ∈ b, H.ring.word (Words.word A) = w x) := by
  induction b with
  | nil => exact (hw.eq hw).neg.congr (fun _ => by simp)
  | cons a b ih =>
    refine (((WNum.word H Γ (Words.word a)).eq hw).or ih).congr ?_
    intro x
    simp

theorem Delta.kind {g : Syntax H.toGraphModel} (form : Delta H g.form) (name : Delta H g.name)
    (matrix : Delta H g.matrix) (k : Kind) : Delta H (test g k) := by
  cases k with
  | name => exact name
  | form => exact form
  | matrix => exact matrix

structure LabelBoth (H : R.Models i) (Γ : Ctx D) (L : Lines.Labels H.ring.Word) : Prop where
  impTag : WNum H Γ (fun _ => L.impTag)
  allTag : WNum H Γ (fun _ => L.allTag)
  form : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
    WNum H Δ a → Both R Δ (fun x => L.form (a x))
  ax : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
    WNum H Δ a → Both R Δ (fun x => L.ax (a x))
  name : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
    WNum H Δ a → Both R Δ (fun x => L.name (a x))

theorem LabelBoth.lift {L : Lines.Labels H.ring.Word} (h : LabelBoth H Γ L)
    {Δ : Ctx D} {r : Δ.X → Γ.X} (e : Ext Δ Γ r) : LabelBoth H Δ L :=
  ⟨h.impTag.lift e,h.allTag.lift e,fun f => h.form (e.comp f),
    fun f => h.ax (e.comp f),fun f => h.name (e.comp f)⟩

end SIT.FragDef
