import Bridge.AxiomCases
import Bridge.NodeEquation
import Bridge.NodeCert
import Bridge.ProvAt

/-!
# Object-language premises of a schematic diagram

Singleton certificates select the holes. Every displayed constructor
has its own elimination equation using the selected child descriptions.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open Form Semantics Node Words
open NodeCert (cert cert_wf)
noncomputable section

namespace Term

def literal (j : Nat) : F :=
  all 0 (imp (hole (.lit j) 0) (Numeral.num 0 (pack (varWord j))).embed)

def ps : Term → List F
  | name j => [cert isName.body (hole (.name j))]
  | arg j => [cert isForm.body (hole (.arg j))]
  | matrix => [cert isMatrix.body (hole .matrix)]
  | lit j => [literal j]
  | one d a => eq1 d (.one d a) a :: a.ps
  | two d a b => eq2 d (.two d a b) a b :: (a.ps ++ b.ps)
  | three d a b c => eq3 d (.three d a b c) a b c :: (a.ps ++ b.ps ++ c.ps)

theorem ps_wf (t : Term) : ∀ p ∈ t.ps, p.WF := by
  induction t with
  | name j =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact cert_wf isName.wf (fun _ => trivial)
  | arg j =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact cert_wf isForm.wf (fun _ => trivial)
  | matrix =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact cert_wf isMatrix.wf (fun _ => trivial)
  | lit j =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact ⟨trivial,(Aux.wf_embed _).mpr (Numeral.wf ..)⟩
  | one d a ih =>
    simp only [ps,List.forall_mem_cons]
    exact ⟨⟨trivial,(Aux.wf_embed _).mpr (ctor1 d).wf,trivial⟩,ih⟩
  | two d a b ha hb =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨⟨trivial,(Aux.wf_embed _).mpr (ctor d).wf,trivial,trivial⟩,ha,hb⟩
  | three d a b c ha hb hc =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append]
    exact ⟨⟨trivial,(Aux.wf_embed _).mpr (ctor3 d).wf,trivial,trivial,trivial⟩,⟨ha,hb⟩,hc⟩

/-- Interpret a schematic leaf by the unique code picked out by its
predicate, using a fixed dummy only when such a code does not exist. -/
def val (m : Outside) (U : Term → m.D → Prop) : Term → m.J.R.Word :=
  fun t => by
    classical
    exact if h : ∃ w : m.J.R.Word, ∀ d, U t d ↔ d = m.v w.code then h.choose else m.J.R.word []

theorem chosen {m : Outside} {U : Term → m.D → Prop} {t : Term}
    {Q : Test} (h : State m Q (U t)) :
    Q m.J (val m U t) ∧ ∀ d, U t d ↔ d = m.v (val m U t).code := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨⟨w,e,p⟩,u⟩ := h.2 _ ha
  have rep : ∀ d, U t d ↔ d = m.v w.code := fun d =>
    ⟨fun g => (u _ g).symm.trans e.symm,fun g => (g.trans e).symm ▸ ha⟩
  have hs : ∃ w : m.J.R.Word, ∀ d, U t d ↔ d = m.v w.code := ⟨w,rep⟩
  have eq : hs.choose = w := m.winj
    ((rep _).mp ((hs.choose_spec _).mpr rfl))
  rw [val,dif_pos hs,eq]
  exact ⟨p,rep⟩

end Term
end
end SIT.Sharp.Recast.Axiom
