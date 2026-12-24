import SIT.SharpWorld
import SIT.SharpLength

/-!
# Every functional model gives a world

The semantic equivalence quantifies over all rank-zero models of the
functional arithmetic. Correctness of the specific relational length
formula follows in each such model.
-/
namespace SIT.Sharp
open FragBuss Semantics
variable {D : Type} {R : Ops D}

def World.ofModels (h : R.Models 0) : World := ⟨D,R,h,means_length h⟩

theorem World.equivalent_models {A : Fm} (h : A.WF) :
    T0.Proves A ↔ ∀ {D : Type} (R : Ops D), R.Models 0 → R.graphs.Valid A := by
  rw [World.equivalent h]
  exact ⟨fun p _ _ h => p (.ofModels h),fun p m => p m.O m.h⟩

end SIT.Sharp
