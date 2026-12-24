import SIT.MatrixDef
import SIT.UniformFunctional
import SIT.ScanSizeDef

/-!
# Linking bounded tree tests to ordinary proof checking

A word of scale at most p fits the storage budget computed from p.
Hence a bounded recognition algorithm for trees gives the same
formula and matrix labels as the uncapped semantic predicates on
every word examined by the proof checker.
-/
namespace SIT.UniformB
open Param (Model Ctx WFun Fun)
variable {m : Model} {x : m.R.Word} {p : m.D}

theorem scanLimit_covers (h : m.M.le x.scale p) :
    m.M.le (Scan.cap x) (scanLimit m p) :=
  m.R.mul_le_mul_left _ (Scan.power_mono h _)

abbrev TreeTest (f : ∀ m : Model, m.R.Word → Prop) :=
  ∀ {Γ : Ctx} {n : Fun Γ} {w : WFun Γ}, Constants Γ → Num Γ n → WNum Γ w →
    Pred Γ (fun m i => m.M.le (Scan.cap (w m i)) (n m i) ∧ f m (w m i))

variable {f : ∀ m : Model, m.R.Word → Prop}

theorem TreeTest.bounded (hf : TreeTest f) :
    ModelSchema.Bounded (capped scanLimit)
      (fun m i => (MatrixScan.syntaxTests m (f m)).cap i.2) := by
  apply MatrixScan.tests_within (capped.k scanLimit) (capped.second scanLimit)
  intro Δ ρ e w hw
  refine ((hw.scale.le ((capped.second scanLimit).lift e)).and
    (hf ((capped.k scanLimit).lift e) ((capped.limit scanLimit).lift e) hw)).congr ?_
  intro m i
  exact and_congr_right fun h => and_iff_right (scanLimit_covers h)

theorem TreeTest.extract (hf : TreeTest f) :
    ∃ t : Graph.Test, Reads t (fun m => (MatrixScan.syntaxTests m (f m)).labels) ∧
      IsBounded t scanLimit :=
  UniformB.extract _ hf.bounded

end SIT.UniformB
