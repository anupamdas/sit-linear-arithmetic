import Rank.LedgerCertified
import Rank.ShelfStd
import Rank.StockPlan
import Blocks.Trace

/-! Interpretation of the finite labels by genuine standard words. -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section

set_option maxRecDepth 4096
namespace Real
open Sharp.Grammar Sharp.MatrixScan Sharp.Syntax
open FragLengthGraph (lengthF)

local notation "N" => Engine.std
variable {Δ : Fm → Prop} {U : Engine.std.X → Prop} {x y z : Engine.std.X} {a b c : T N}



def label (Δ : Fm → Prop) : MarksOn N
  | 0, _ => True
  | 1, x => ∃ a : T N, x = a.code ∧ a.isName
  | 2, x => ∃ a : T N, x = a.code ∧ Formed a
  | 3, x => ∃ a : T N, x = a.code ∧ Mat a
  | 4, x => ∃ A : Fm, x = (code A : Engine.std.X) ∧ Δ A
  | _, _ => False

def own (Δ : Fm → Prop) (U : Engine.std.X → Prop) : MarksOn N :=
  fun i x => U x ∧ label Δ i x

theorem domain (Δ : Fm → Prop) (U : Engine.std.X → Prop) : own Δ U 0 = U :=
  funext fun _ => propext (and_iff_left trivial)

theorem index_bound {i : ℕ} (a : own Δ U i x) : U x ∧ i ≤ 4 := by
  refine ⟨a.1,?_⟩
  rcases i with (_|_|_|_|_|i)
  all_goals first | decide | exact False.elim a.2

theorem named (Δ : Fm → Prop) (U : Engine.std.X → Prop) : nameLaw N (own Δ U) := by
  intro x v
  rw [varExact]
  exact ⟨And.right,fun t => ⟨v.1,t⟩⟩

theorem one (a : own Δ U 1 x) : ∃ t : T N, x = t.code ∧ t.isName := a.2
theorem two (a : own Δ U 2 x) : ∃ t : T N, x = t.code ∧ Formed t := a.2
theorem three (a : own Δ U 3 x) : ∃ t : T N, x = t.code ∧ Mat t := a.2
theorem four (a : own Δ U 4 x) : ∃ A : Fm, x = (code A : Engine.std.X) ∧ Δ A := a.2

theorem matrix (w : own Δ U 3 a.code) : Mat a := by
  obtain ⟨t,e,b⟩ := three w
  rwa [eqcode.mpr e]

theorem keep {p : Prop} (d : Formed a) (e : p → Mat a) :
    keeps (own Δ U) a.code p :=
  fun t => ⟨⟨t.1,a,rfl,d⟩,fun h => ⟨t.1,a,rfl,e h⟩⟩

theorem record {A : Fm} (g : own Δ U 4 (code A)) : Δ A := by
  obtain ⟨B,h,p⟩ := four g
  rwa [Words.code_inj (a := A) (b := B) h]

theorem avoid (h : a.isName) (g : a.code ≠ (pack (varWord 1) : Engine.std.X)) : Absent a := by
  exact (Absent.name_iff h).mpr (fun e => g ((eqcode.mp e).trans (literal N _).symm))

end Real
end
end Rank.Gap.Check
