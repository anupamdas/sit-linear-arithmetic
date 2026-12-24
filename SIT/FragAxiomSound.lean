import SIT.FragAxiomIndex
import SIT.FragSchemaTyped

/-!
# Proof templates for all guarded Hilbert schemes

The auxiliary predicates are arbitrary, with no auxiliary induction.
The singleton premises suffice to select the leaves. The constructor
premises force every value of the root predicate to name an axiom
of the concrete parser. This proves the conclusion of the template
in all functional models of the indicated positive level.
-/
namespace SIT.FragAxiom
open Form Semantics FragPositive FragNode FragNodeEquation Words
open NodeCert (cert cert_wf)
open FragLengthGraph (lengthF)
open Patterns (chain)
noncomputable section
variable {i : Nat} {D : Type} {R : FragBuss.Ops D} {H : R.Models i} {hi : 1 ≤ i}
    {U : Term → D → Prop} {σ : Val D}

namespace Term
local notation "μ" => words H hi
local notation "M" => concrete H hi

theorem singleton {j : Term} {Q : Test} (g : Graph [0] (coded Q))
    (h : Aux.sat R.graphs U σ (cert g.body (hole j))) :
    Q μ (val μ U j) ∧ ∀ d, U j d ↔ d = (val μ U j).code :=
  chosen (m := μ) (U := U) (t := j)
    ((sat_cert (m := μ) U σ g (p := U j) (A := hole j) (fun _ _ => Iff.rfl)).mp h)

theorem sound (H : R.Models i) (hi : 1 ≤ i) (t : Term)
    (h : ∀ p ∈ t.ps i, Aux.sat R.graphs U σ p) :
    t.checks (m := concrete H hi) (val (words H hi) U) ∧
    ∀ d, U t d → d = (t.eval (m := concrete H hi) (val (words H hi) U)).code := by
  change ∀ p ∈ t.ps i, Aux.sat (words H hi).M U σ p at h
  induction t with
  | name j =>
    have q := singleton (H := H) (hi := hi) (j := .name j) isName (h _ (List.mem_cons_self ..))
    exact ⟨q.1,fun d => (q.2 d).mp⟩
  | arg j =>
    have q := singleton (H := H) (hi := hi) (j := .arg j) isForm (h _ (List.mem_cons_self ..))
    exact ⟨q.1,fun d => (q.2 d).mp⟩
  | matrix =>
    have q := singleton (H := H) (hi := hi) (j := .matrix) (isMatrix lengthF i)
      (h _ (List.mem_cons_self ..))
    exact ⟨q.1,fun d => (q.2 d).mp⟩
  | lit j =>
    change ∀ p ∈ (lit j).ps i, Aux.sat R.graphs U σ p at h
    refine ⟨trivial,?_⟩
    have ht := h _ (List.mem_cons_self ..)
    simp only [literal,Aux.sat,Aux.sat_embed,H.ring.toStandard.num_iff,set_self] at ht
    rw [eval,Semantics.RingOps.word_code]
    exact ht
  | one d a ih =>
    simp only [ps,List.forall_mem_cons] at h
    obtain ⟨g,ga⟩ := h
    obtain ⟨ha,ea⟩ := ih ga
    refine ⟨ha,?_⟩
    simp only [eq1,raw1,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor1 d).sat (words H hi),G1,
      set_self,set_other (by decide : 0 ≠ 2)] at g
    intro z hz
    obtain ⟨_,⟨x,rfl,e⟩,hx⟩ := g z hz
    rw [eval,← FragWord.Word.code_inj (words H hi).ind.laws (ea _ hx)]
    exact e.symm
  | two d a b iha ihb =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append] at h
    obtain ⟨g,ga,gb⟩ := h
    obtain ⟨ha,ea⟩ := iha ga
    obtain ⟨hb,eb⟩ := ihb gb
    refine ⟨⟨ha,hb⟩,?_⟩
    simp only [eq2,raw2,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor d).sat (words H hi),G2,
      set_self,set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),
      set_other (by decide : 2 ≠ 3)] at g
    intro z hz
    obtain ⟨_,_,⟨x,y,rfl,rfl,e⟩,hx,hy⟩ := g z hz
    rw [eval,← FragWord.Word.code_inj (words H hi).ind.laws (ea _ hx),← FragWord.Word.code_inj (words H hi).ind.laws (eb _ hy)]
    exact e.symm
  | three d a b c iha ihb ihc =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append] at h
    obtain ⟨g,⟨ga,gb⟩,gc⟩ := h
    obtain ⟨ha,ea⟩ := iha ga
    obtain ⟨hb,eb⟩ := ihb gb
    obtain ⟨hc,ec⟩ := ihc gc
    refine ⟨⟨ha,hb,hc⟩,?_⟩
    simp only [eq3,raw3,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor3 d).sat (words H hi),G3,
      set_self,set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),
      set_other (by decide : 0 ≠ 4),set_other (by decide : 2 ≠ 3),
      set_other (by decide : 2 ≠ 4),set_other (by decide : 3 ≠ 4)] at g
    intro z hz
    obtain ⟨_,_,_,⟨x,y,w,rfl,rfl,rfl,e⟩,hx,hy,hw⟩ := g z hz
    rw [eval,← FragWord.Word.code_inj (words H hi).ind.laws (ea _ hx),← FragWord.Word.code_inj (words H hi).ind.laws (eb _ hy),
      ← FragWord.Word.code_inj (words H hi).ind.laws (ec _ hw),FragWord.Word.cat_assoc]
    exact e.symm

end Term

namespace Scheme
open Term (val)

def guard (p : Nat × Nat) : List F :=
  [cert isName.body (hole (.name p.1)),cert isName.body (hole (.name p.2)),
    all 0 (imp (hole (.name p.1) 0) (neg (hole (.name p.2) 0)))]

def ps (s : Scheme) (i : Nat) := s.root.ps i ++ s.ne.flatMap guard
def star (s : Scheme) (i : Nat) : F :=
  all 0 (imp (hole s.root 0) (UniformB.provAt (checker i)).embed)

theorem guard_wf (p : Nat × Nat) : ∀ A ∈ guard p, A.WF := by
  simp only [guard,List.forall_mem_cons]
  exact ⟨cert_wf isName.wf (fun _ => trivial),cert_wf isName.wf (fun _ => trivial),
    ⟨trivial,trivial⟩,by simp⟩

theorem guard_ne (H : R.Models i) (hi : 1 ≤ i) {p : Nat × Nat}
    (h : ∀ A ∈ guard p, Aux.sat R.graphs U σ A) :
    val (words H hi) U (.name p.1) ≠ val (words H hi) U (.name p.2) := by
  simp only [guard,List.forall_mem_cons] at h
  have x := (Term.singleton (H := H) (hi := hi) isName h.1).2
  have y := (Term.singleton (H := H) (hi := hi) isName h.2.1).2
  have g := h.2.2.1
  simp only [Aux.sat,set_self] at g
  exact fun he => g _ ((x _).mpr rfl) ((y _).mpr (congrArg _ he))

theorem ps_wf (s : Scheme) (i : Nat) : ∀ A ∈ s.ps i, A.WF := by
  rw [ps,List.forall_mem_append]
  refine ⟨s.root.ps_wf i,?_⟩
  intro A ha
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
  exact guard_wf p A hp

theorem valid {s : Scheme} (hg : s.good) (H : R.Models i) (hi : 1 ≤ i)
    (U : Term → D → Prop) (σ : Val D) (h : ∀ A ∈ s.ps i, Aux.sat R.graphs U σ A) :
    Aux.sat R.graphs U σ (s.star i) := by
  rw [ps,List.forall_mem_append] at h
  obtain ⟨hc,e⟩ := s.root.sound H hi h.1
  have hs : s.sep (m := concrete H hi) (val (words H hi) U) := fun p hp =>
    guard_ne H hi (fun A ha => h.2 A (List.mem_flatMap.mpr ⟨p,hp,ha⟩))
  have ax := hg.2.2.2.2 (m := concrete H hi) _ hc hs
  have hf := FragCheck.GuardBridge.ax_form H hi FragU.cleanLength (length_meaning H hi) ax
  have ha := Proves.ax (H := H) (hi := hi) hf ax
  simp only [star,Aux.sat,Aux.sat_embed,sat_provAt H hi,set_self]
  exact fun d hd => ⟨_,(e d hd).symm,ha⟩

private theorem wf_chain {ps : List F} {A : F} (hw : ∀ B ∈ ps, B.WF) (ha : A.WF) :
    (chain ps A).WF := by
  induction ps with
  | nil => exact ha
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hw
    exact ⟨hw.1,ih hw.2⟩

private theorem sat_chain {ps : List F} {A : F}
    (h : (∀ B ∈ ps, Aux.sat R.graphs U σ B) → Aux.sat R.graphs U σ A) :
    Aux.sat R.graphs U σ (chain ps A) := by
  induction ps with
  | nil => exact h (by simp)
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    exact fun hp => ih (fun ht => h ⟨hp,ht⟩)

theorem provable (hi : 1 ≤ i) {s : Scheme} (hg : s.good) :
    FragCalc.Provable (T i).allowed (T i).axioms (chain (s.ps i) (s.star i)) := by
  apply complete_aux
  · exact wf_chain (s.ps_wf i) ⟨trivial,(Aux.wf_embed _).mpr ⟨trivial,(checker i).wf⟩⟩
  · intro D R H U σ
    exact sat_chain (valid hg H hi U σ)

end Scheme
end
end SIT.FragAxiom
