import SIT.FragAdmission
import SIT.FragPresentationBase

namespace SIT.FragPresentation

/-- The original Hilbert scheme with the guarded induction tests.
The original graph vocabulary is unchanged. -/
def theory (L : Fm) (hw : L.WF) (i : Nat) : FragModal.Theory :=
  ⟨admits L i, extension L, extension_wf hw, base_mem L⟩

theorem pos {L : Fm} {i : Nat} (hw : L.WF) (hi : 1 ≤ i) : (theory L hw i).Positive :=
  positive L hi

end SIT.FragPresentation
