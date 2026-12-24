import SIT.FragModalReplayResult
import SIT.FragCheckDefCore

/-!
# First-level definability of literal printing

For any fixed template the scale and payload of the result are terms
in those of its arguments. Arbitrarily large arguments need no bounded
quantifier elimination or extra induction.
-/
namespace SIT.FragDef
open FragBuss Semantics FragModal Words
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
    {Γ : Ctx D} {P : Type} {f : Γ.X → P → H.ring.Word}

theorem WNum.print (hi : 1 ≤ i)
    (hf : ∀ a, WNum H Γ (fun x => f x a)) (A : Form P) :
    WNum H Γ (fun x => Model.print (m := H.toGraphModel) (positive hi) (f x) A) := by
  induction A with
  | hole a _ => exact hf a
  | atom a => exact .word H Γ (atomWord a)
  | neg _ h => exact (WNum.word H Γ [.neg]).cat h hi
  | imp _ _ a b => exact (WNum.word H Γ [.imp]).cat (a.cat b hi) hi
  | iff _ _ a b => exact (WNum.word H Γ [.iff]).cat (a.cat b hi) hi
  | all i _ h => exact (WNum.word H Γ [.all]).cat ((WNum.word H Γ (varWord i)).cat h hi) hi
  | bd i j _ h =>
    exact (WNum.word H Γ [.bd]).cat ((WNum.word H Γ (varWord i)).cat
      ((WNum.word H Γ (varWord j)).cat h hi) hi) hi

theorem WNum.wrapped (hi : 1 ≤ i) (hf : ∀ a, WNum H Γ (fun x => f x a))
    (A : Form P) (W : List Nat) (v : Nat) :
    WNum H Γ (fun x => Model.print (m := H.toGraphModel) (positive hi) (f x)
      (A.subst (pass W v))) :=
  WNum.print hi hf _

end SIT.FragDef
