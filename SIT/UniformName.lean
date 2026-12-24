import SIT.ModelNames
import SIT.UniformWord

/-! Uniform bounded test on the two components of a packed variable name. -/
namespace SIT.UniformB
open Param (Ctx WFun)
variable {Γ : Ctx} {w : WFun Γ}

theorem WNum.isName (h : WNum Γ w) (k : Constants Γ) :
    Pred Γ (fun m x => (w m x).isName) :=
  h.raw.mul k.sixteen h.scale

end SIT.UniformB
