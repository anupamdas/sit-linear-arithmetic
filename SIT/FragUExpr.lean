import SIT.FragUWord
import SIT.FragCheckModel
import SIT.FragDefFun

/-!
# Uniform word expressions for ordinary Hilbert axiom patterns

The model is quantified inside the interpretation. One expression gives
one pair of terms for scale and payload across the entire model class.
-/
namespace SIT.FragU
open FragTable FragBuss ModelSchema

variable {Γ : Ctx} {w : WFn Γ}

theorem WNum.expr {ρ : ∀ m : Model, Γ.X m → Nat → m.R.Word}
    (hρ : ∀ j, WNum Γ (fun m x => ρ m x j)) (e : Expr) :
    WNum Γ (fun m x => FragCheck.Pattern.expr (positive (Nat.le_refl 1))
      m.h.toGraphModel (ρ m x) e) := by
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

end SIT.FragU
