import Pair.Letters
import Pair.Answer

/-! The two tapes give a total, single-valued graph on actual model words. -/
namespace Rank.PairScan
open SIT SIT.Words SIT.Sharp Engine
noncomputable section

variable (ts : List Tok) (s : World) (w : s.R.Word)

theorem query_iff (z : s.D) :
    Query ts s w z ↔ z = Grammar.tallies.tally ts s w := by
  obtain ⟨L⟩ := (letters_scan ts s w).ledger s.h (size_small s w)
  rw [← tally_ref ts s w L]
  exact value_iff (m:=ofSharp s) s.h (size_small s w) (letters_scan ts s w) L z

theorem total : ∃ z, Query ts s w z := ⟨_,(query_iff ts s w _).mpr rfl⟩

def count := Classical.choose (total ts s w)

theorem count_spec : Query ts s w (count ts s w) :=
  Classical.choose_spec (total ts s w)

theorem count_eq : count ts s w = Grammar.tallies.tally ts s w :=
  (query_iff ts s w _).mp (count_spec ts s w)

theorem count_bound : s.O.le (count ts s w) (s.h.size w) := by
  obtain ⟨u,v,_,a⟩ := count_spec ts s w
  exact a.2.1.1.trans (width_zero ..).le

end
end Rank.PairScan
