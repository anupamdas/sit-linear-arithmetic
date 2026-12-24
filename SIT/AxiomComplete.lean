import SIT.AxiomFamily
import SIT.AxiomUse

/-! A single bounded replay block for all ordinary axiom lines. -/
namespace SIT.AxiomFrame
open NodeLayout

theorem family {k : Nat} (hk : 8 ≤ k) (hb : baseDepth ≤ k) : AxiomFamily k := by
  apply family_of hk hb
  intro s hg
  obtain ⟨xs,r⟩ := Scheme.use_rate hg
  exact ⟨xs,fun W hw hc => r W hc hw⟩

end SIT.AxiomFrame
