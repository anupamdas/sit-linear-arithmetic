import SIT.NodeAttach
import SIT.GenComplete
import SIT.CertPass

/-!
# Joining the two bounded constructions for ordinary H

The certificate proof is built alongside the table and becomes the
prefix of every later proof. Each use of implication caching and
generalization below invokes the proved Hilbert template for that rule.
Only the generation of one selected certificate and the axiom block
remain explicit inputs.
-/
namespace SIT.NodeLayout
open Semantics Scan Words OrdinaryH UniformB
open Scan.Grammar (counts)
open Param (Model)
open SIT.WordReplay
open Arithmetic (base)

variable {W : List Nat} {k C D E G R : Nat} {m : Model}
    {p t q a b : m.R.Word} {A : Fm}

/-- Construct a typed table and a proof of the selected certificates
for exactly its entries under one numerical bound. -/
theorem seed (src : (m.R.stream m.ind).accept (labels m) p (m.R.word (word A)))
    (emit : NodeCert.EmitOne W k C m (power m p.scale (NodeCert.degree W k C)) p) :
    ∃ t q : m.R.Word, Data W k A p t ∧ Good (labels m) q ∧
      m.M.le q.scale (power m p.scale (NodeCert.degree W k C)) ∧
      NodeCert.Certified t q := by
  have live := (m.R.stream m.ind).accept_member _ src
  have form : ∀ a, (m.R.stream m.ind).member p a → counts.form m a :=
    fun a ⟨r,hr⟩ => (src.1.2 r a hr).1
  let n := power m p.scale (NodeCert.degree W k C)
  have budget : m.M.le (power m p.scale (NodeCert.degree W k C)) n := m.R.refl _
  obtain ⟨t,ht,q,hq,hr,hkeys,aux⟩ := ModelTable.build_bounded
    (NodeCert.budget_credit budget) (NodeCert.init live budget)
    (NodeCert.step live form budget emit)
  refine ⟨t,q,⟨src,⟨n,ht,⟨hr.1,hr.2.1,fun r a b h => (hr.2.2 r a b h).1⟩,hkeys⟩,?_⟩,
    aux.1.2,hq,aux.2.1⟩
  rintro a b ⟨r,hr'⟩
  exact (hr.2.2 r a b hr').2.2

def AxiomCase (W : List Nat) (k E : Nat) :=
  ∀ {m : Model} {A : Fm} {p t q a u : m.R.Word},
    Data W k A p t → NodeCert.Certified t q →
    (m.R.stream m.ind).member p a → (labels m).ax a →
    Pref q u → Good (labels m) u →
    Emits (labels m) E u a (tableLift checker t a)

theorem Data.blocks (h : Data W k A p t) (cert : NodeCert.Certified t q)
    (ax : AxiomCase W k E) (gen : AuxGen.Case W G) (attach : CacheCase W R) :
    Blocks (E+G+R) p q t where
  ax _ _ ha ha' e g := (ax h cert ha ha' e g).raise (by omega)
  gen _ _ _ _ ha hv _ he _ g hs := (gen h ha hv he g hs).raise (by omega)
  attach _ _ _ hi ha hb e g hs := (attach h cert hi ha hb e g hs).raise (by omega)

def Certificates (W : List Nat) (k C : Nat) :=
  ∀ (m : Model) (n : m.D) (p : m.R.Word), NodeCert.EmitOne W k C m n p

theorem joint (hk : A.len ≤ k)
    (certs : Certificates W k C) (ax : AxiomCase W k E)
    (gen : AuxGen.Case W G) (attach : CacheCase W R) :
    Prepared labels ((layout W).cost+(E+G+R)+overhead checker) (NodeCert.degree W k C)
      A (star checker (desc W A)) := by
  intro m p src
  obtain ⟨t,q,h,good,le,cert⟩ := seed src (certs m _ p)
  exact h.setup hk good le (h.blocks cert ax gen attach)

end SIT.NodeLayout
