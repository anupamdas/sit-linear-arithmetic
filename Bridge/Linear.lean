import Bridge.Certify
import Bridge.LocalReady


/-!
# Mixed replay with an interpreted assertion of provability

The source and target streams both use exactly the polynomial-induction
matcher. The construction takes place under sharp successor induction.
-/
namespace SIT.Sharp.Recast
variable [View]
open FragDef FragBuss Semantics Form Words
noncomputable section

namespace Replay
variable {W : List Nat}

theorem supply (A : Fm) (d : Nat) (h : 14 ≤ d) (hd : Padded.fixedDepth ≤ d)
    (hw : 0 ∉ W) (L : Node.Library W) (P : Node.Projection.Tool W) (c : Axiom.Collection W) :
    Padded.Supply A W d (CertTape.cost d (L.names.batchRate (queries c).length + localRate L P))
      (Axiom.budget c hw + Padded.fixedRate W) := by
  intro m p _ u
  obtain ⟨q,g,done,bound⟩ := certify_all L.names (localPrint L P u) (localDelivers L P u c)
  apply u.withReaders (Ctx.start m.O)
  intro Γ _ _ σ x hx _ hr
  obtain ⟨R,r,k⟩ := done.kit hw h hd hr
  exact ⟨Γ,σ,x,q,R,hx,g,bound,done.certificates,r,k⟩
end Replay

namespace Ordinary
/-- Every internally accepted word can be replayed with linear bit length.
This includes words and individual lines of nonstandard length. -/
theorem linear (A : Fm) : ∃ n, Linear A n := by
  obtain ⟨W,hw,⟨L⟩,⟨g⟩,⟨c⟩⟩ := Axiom.library
  obtain ⟨P⟩ := Node.Projection.Tool.make hw L.projection
  let d := max A.len (max 14 Padded.fixedDepth)
  exact Padded.linear g hw (Nat.le_max_left ..)
    (Replay.supply A d (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) hw L P c)

end Ordinary
end
end SIT.Sharp.Recast
