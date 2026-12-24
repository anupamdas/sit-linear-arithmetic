import SIT.SharpDef
import SIT.SharpProducts

/-! # Definability of bit tests at rank zero -/

namespace SIT.Sharp
open FragBuss FragDef
variable {D : Type} {R : Ops D} {Γ : Ctx D} {x j : Fn Γ}

theorem Bit.definable (hx : Num R Γ x) (hj : Num R Γ j) :
    Pred R Γ (fun s => Bit R (x s) (j s)) :=
  (hx.msp hj).eqS ((hx.msp hj.succ).add (hx.msp hj.succ)).succ

end SIT.Sharp
