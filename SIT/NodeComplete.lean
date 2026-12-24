import SIT.NodeApply
import SIT.NodeRates

/-! The certificate pass, with its constructor, name and default
proofs, in every model of the original arithmetic theory. -/
namespace SIT.NodeCert
open NodeLayout
open OrdinaryH
open Arithmetic (base)

theorem complete (k : Nat) : CertificateFamily k := by
  have variables : Ready (fun W => ∃ D, VarCert.Case W D) := VarCert.complete
  have names : Ready NameTemplates.Library := NameTemplates.library
  obtain ⟨xs,h⟩ := rates.and (variables.and names)
  refine ⟨xs,?_⟩
  intro W hw hx
  obtain ⟨rate,⟨D,vc⟩,lib⟩ := h W hw hx
  obtain ⟨R,sep⟩ := NameTemplates.separation hw lib
  obtain ⟨E,r⟩ := rate (layout W).cost (D+R)
  obtain ⟨L,hf⟩ := fallback_rate hw
  exact ⟨E+L,by_handlers hf (handler1 vc r) (handler2 vc r) (handler3 vc sep r) k⟩

theorem bounded (A : Fm) {k : Nat} (hk : A.len ≤ k) (ha : AxiomFamily k) :
    ∃ j, Provable base (UniformB.replaySentence checker A j) :=
  ordinary_bound A hk (complete _) ha

theorem d3 (A : Fm) {k : Nat} (hk : A.len ≤ k) (ha : AxiomFamily k) :
    Provable base (.imp (theory.box A) (theory.box (theory.box A))) :=
  ordinary_d3 A hk (complete _) ha

theorem sit {k : Nat} (hk : theory.G.len ≤ k) (ha : AxiomFamily k) :
    Provable base (.imp theory.Con (.neg (theory.box theory.Con))) :=
  ordinary_sit hk (complete _) ha

end SIT.NodeCert
