import SIT.FragAxiomCases
import SIT.FragNodeEquation
import SIT.FragCalcNameNodes
import SIT.FragNodePass

/-!
# Local premises for the guarded axiom frames

One auxiliary letter is used for every distinct displayed term. Repeated
terms have exactly the same letter, even when their source occurrences
are far apart. The matrix uses the certificate for the full guarded
test at the current level, including the polarity and side checks.
-/
namespace SIT.FragAxiom
open Form Semantics FragPositive FragNode FragNodeEquation Words
open NodeCert (cert cert_wf)
open FragLengthGraph (lengthF)
noncomputable section

variable {i : Nat} {D : Type} {R : FragBuss.Ops D}

abbrev concrete (H : R.Models i) (hi : 1 ≤ i) : Model :=
  ⟨T i, Names.bundle H hi, Names.hp hi, Names.grammar H hi⟩

namespace Term

def literal (j : Nat) : F :=
  all 0 (imp (hole (.lit j) 0) (Numeral.num 0 (pack (varWord j))).embed)

def ps (i : Nat) : Term → List F
  | name j => [cert isName.body (hole (.name j))]
  | arg j => [cert (Pass.test i .form) (hole (.arg j))]
  | matrix => [cert (Pass.test i .matrix) (hole .matrix)]
  | lit j => [literal j]
  | one d a => eq1 d (.one d a) a :: a.ps i
  | two d a b => eq2 d (.two d a b) a b :: (a.ps i ++ b.ps i)
  | three d a b c => eq3 d (.three d a b c) a b c :: (a.ps i ++ b.ps i ++ c.ps i)

theorem ps_wf (t : Term) (i : Nat) : ∀ p ∈ t.ps i, p.WF := by
  induction t with
  | name j =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact cert_wf isName.wf (fun _ => trivial)
  | arg j =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact cert_wf isForm.wf (fun _ => trivial)
  | matrix =>
    simp only [ps,List.mem_singleton,forall_eq]
    exact cert_wf (isMatrix lengthF i).wf (fun _ => trivial)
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
def val (m : FragTable.Model) (U : Term → m.D → Prop) : Term → m.R.Word :=
  fun t => by
    classical
    exact if h : ∃ w : m.R.Word, ∀ d, U t d ↔ d = w.code then h.choose else m.R.word []

theorem chosen {m : FragTable.Model} {U : Term → m.D → Prop} {t : Term}
    {Q : Test} (h : State m Q (U t)) :
    Q m (val m U t) ∧ ∀ d, U t d ↔ d = (val m U t).code := by
  obtain ⟨a,ha⟩ := h.1
  obtain ⟨⟨w,e,p⟩,u⟩ := h.2 _ ha
  have rep : ∀ d, U t d ↔ d = w.code := fun d =>
    ⟨fun g => (u _ g).symm.trans e.symm,fun g => (g.trans e).symm ▸ ha⟩
  have hs : ∃ w : m.R.Word, ∀ d, U t d ↔ d = w.code := ⟨w,rep⟩
  have eq : hs.choose = w := FragWord.Word.code_inj m.ind
    ((rep _).mp ((hs.choose_spec _).mpr rfl))
  rw [val,dif_pos hs,eq]
  exact ⟨p,rep⟩

end Term
end
end SIT.FragAxiom
