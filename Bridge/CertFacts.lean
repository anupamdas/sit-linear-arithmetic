import Bridge.CertPass
import Bridge.NodeRule
import Bridge.ReplayStep

/-! # Formation and matrix certificates as a sharp row invariant -/
namespace SIT.Sharp.Recast.CertTape
variable [View]
open FragDef Semantics FragLengthGraph Build Node
noncomputable section
variable {m : World} {Γ : Ctx m.D} {p B q : m.R.Word} {W : List Nat}
  {d : Nat} (u : Data p d W)

def Facts (B q : m.R.Word) :=
  m.stream.member q (Field.formula.line (u.term B)) ∧
    ((Syntax.exam m).matrix B → m.stream.member q (Field.matrix.line (u.term B)))

theorem stable : Stable (Facts u) := by
  intro B q v e h
  exact ⟨Chronological.member_extend e h.1,fun f => Chronological.member_extend e (h.2 f)⟩

theorem factDef (hg : Binds m Γ (fun _ => u.get)) : FactDef p d Γ (Facts u) := by
  intro Δ r e A v ha hv hret
  apply u.read_term (hg.lift e) ha.toWordDef hret (P:=fun y b =>
    m.stream.member (v y) (Field.formula.line b) ∧
      ((Syntax.exam m).matrix (A y) → m.stream.member (v y) (Field.matrix.line b)))
  intro Θ _ g b hb
  have member (f : Field) := (hv.toWordDef.lift g).member
    (WordDef.printed (f:=fun y (_ : Bool) => b y) (fun _ => hb) (NodeCert.leaf f.judge.body))
  exact (member .formula).and (((ha.lift g).matrix lengthF).imp (member .matrix))

end
end SIT.Sharp.Recast.CertTape
