import SIT.SharpAxiomIndex

/-!
# Sound object-language axiom templates for T0 with MSP

The auxiliary letters are arbitrary unary predicates. No new induction
instance is needed. Repeated holes share a letter and each equality is
forced directly by the actual constructor graphs.
-/
namespace SIT.Sharp.Axiom
open Form Semantics Node Words Ordinary
open NodeCert (cert cert_wf)
open Patterns (chain)
noncomputable section
variable {m : World} {U : Term → m.D → Prop} {σ : Val m.D}

namespace Term
theorem singleton {j : Term} {Q : Test} (g : Graph [0] (coded Q))
    (h : Aux.sat m.M U σ (cert g.body (hole j))) :
    Q m (val m U j) ∧ ∀ d, U j d ↔ d = (val m U j).code :=
  chosen (m := m) (U := U) (t := j)
    ((sat_cert (m := m) U σ g (p := U j) (A := hole j) (fun _ _ => Iff.rfl)).mp h)

theorem sound (t : Term)
    (h : ∀ p ∈ t.ps, Aux.sat m.M U σ p) :
    t.checks (m := m) (val m U) ∧
    ∀ d, U t d → d = (t.eval (m := m) (val m U)).code := by

  induction t with
  | name j =>
    have q := singleton (m := m) (j := .name j) isName (h _ (List.mem_cons_self ..))
    exact ⟨q.1,fun d => (q.2 d).mp⟩
  | arg j =>
    have q := singleton (m := m) (j := .arg j) isForm (h _ (List.mem_cons_self ..))
    exact ⟨q.1,fun d => (q.2 d).mp⟩
  | matrix =>
    have q := singleton (m := m) (j := .matrix) isMatrix
      (h _ (List.mem_cons_self ..))
    exact ⟨q.1,fun d => (q.2 d).mp⟩
  | lit j =>
    change ∀ p ∈ (lit j).ps, Aux.sat m.M U σ p at h
    refine ⟨trivial,?_⟩
    have ht := h _ (List.mem_cons_self ..)
    simp only [literal,Aux.sat,Aux.sat_embed,m.R.toStandard.num_iff,set_self] at ht
    rw [eval,Semantics.RingOps.word_code]
    exact ht
  | one d a ih =>
    simp only [ps,List.forall_mem_cons] at h
    obtain ⟨g,ga⟩ := h
    obtain ⟨ha,ea⟩ := ih ga
    refine ⟨ha,?_⟩
    simp only [eq1,raw1,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor1 d).sat m,G1,
      set_self,set_other (by decide : 0 ≠ 2)] at g
    intro z hz
    obtain ⟨_,⟨x,rfl,e⟩,hx⟩ := g z hz
    rw [eval,← FragWord.Word.code_inj m.ind (ea _ hx)]
    exact e.symm
  | two d a b iha ihb =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append] at h
    obtain ⟨g,ga,gb⟩ := h
    obtain ⟨ha,ea⟩ := iha ga
    obtain ⟨hb,eb⟩ := ihb gb
    refine ⟨⟨ha,hb⟩,?_⟩
    simp only [eq2,raw2,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor d).sat m,G2,
      set_self,set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),
      set_other (by decide : 2 ≠ 3)] at g
    intro z hz
    obtain ⟨_,_,⟨x,y,rfl,rfl,e⟩,hx,hy⟩ := g z hz
    rw [eval,← FragWord.Word.code_inj m.ind (ea _ hx),← FragWord.Word.code_inj m.ind (eb _ hy)]
    exact e.symm
  | three d a b c iha ihb ihc =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append] at h
    obtain ⟨g,⟨ga,gb⟩,gc⟩ := h
    obtain ⟨ha,ea⟩ := iha ga
    obtain ⟨hb,eb⟩ := ihb gb
    obtain ⟨hc,ec⟩ := ihc gc
    refine ⟨⟨ha,hb,hc⟩,?_⟩
    simp only [eq3,raw3,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,(ctor3 d).sat m,G3,
      set_self,set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),
      set_other (by decide : 0 ≠ 4),set_other (by decide : 2 ≠ 3),
      set_other (by decide : 2 ≠ 4),set_other (by decide : 3 ≠ 4)] at g
    intro z hz
    obtain ⟨_,_,_,⟨x,y,w,rfl,rfl,rfl,e⟩,hx,hy,hw⟩ := g z hz
    rw [eval,← FragWord.Word.code_inj m.ind (ea _ hx),← FragWord.Word.code_inj m.ind (eb _ hy),
      ← FragWord.Word.code_inj m.ind (ec _ hw),assoc]
    exact e.symm

end Term

namespace Scheme
open Term (val)

def guard (p : Nat × Nat) : List F :=
  [cert isName.body (hole (.name p.1)),cert isName.body (hole (.name p.2)),
    all 0 (imp (hole (.name p.1) 0) (neg (hole (.name p.2) 0)))]

def ps (s : Scheme) := s.root.ps ++ s.ne.flatMap guard
def star (s : Scheme) : F :=
  all 0 (imp (hole s.root 0) (UniformB.provAt checker).embed)

theorem guard_wf (p : Nat × Nat) : ∀ A ∈ guard p, A.WF := by
  simp only [guard,List.forall_mem_cons]
  exact ⟨cert_wf isName.wf (fun _ => trivial),cert_wf isName.wf (fun _ => trivial),
    ⟨trivial,trivial⟩,by simp⟩

theorem guard_ne {p : Nat × Nat}
    (h : ∀ A ∈ guard p, Aux.sat m.M U σ A) :
    val m U (.name p.1) ≠ val m U (.name p.2) := by
  simp only [guard,List.forall_mem_cons] at h
  have x := (Term.singleton (m := m) isName h.1).2
  have y := (Term.singleton (m := m) isName h.2.1).2
  have g := h.2.2.1
  simp only [Aux.sat,set_self] at g
  exact fun he => g _ ((x _).mpr rfl) ((y _).mpr (congrArg _ he))

theorem ps_wf (s : Scheme) : ∀ A ∈ s.ps, A.WF := by
  rw [ps,List.forall_mem_append]
  refine ⟨s.root.ps_wf,?_⟩
  intro A ha
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
  exact guard_wf p A hp

theorem valid {s : Scheme} (hg : s.good) (m : World)
    (U : Term → m.D → Prop) (σ : Val m.D) (h : ∀ A ∈ s.ps, Aux.sat m.M U σ A) :
    Aux.sat m.M U σ (s.star) := by
  rw [ps,List.forall_mem_append] at h
  obtain ⟨hc,e⟩ := s.root.sound (m := m) h.1
  have hs : s.sep (m := m) (val m U) := fun p hp =>
    guard_ne (m := m) (p := p) (fun A ha => h.2 A (List.mem_flatMap.mpr ⟨p,hp,ha⟩))
  have ax : (Syntax.labels m).ax (s.root.eval (m := m) (val m U)) := by
    rw [Syntax.labels,Matcher.labels_eq]
    exact hg.2.2.2.2 (m := m) _ hc hs
  have hf := Syntax.ax_form ax
  have ha := Proves.ax (m := m) hf ax
  simp only [star,Aux.sat,Aux.sat_embed,sat_provAt m,set_self]
  exact fun d hd => ⟨_,(e d hd).symm,ha⟩

private theorem wf_chain {ps : List F} {A : F} (hw : ∀ B ∈ ps, B.WF) (ha : A.WF) :
    (chain ps A).WF := by
  induction ps with
  | nil => exact ha
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hw
    exact ⟨hw.1,ih hw.2⟩

private theorem sat_chain {ps : List F} {A : F}
    (h : (∀ B ∈ ps, Aux.sat m.M U σ B) → Aux.sat m.M U σ A) :
    Aux.sat m.M U σ (chain ps A) := by
  induction ps with
  | nil => exact h (by simp)
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    exact fun hp => ih (fun ht => h ⟨hp,ht⟩)

theorem provable {s : Scheme} (hg : s.good) :
    FragCalc.Provable T0.allowed T0.axioms (chain (s.ps) (s.star)) := by
  apply complete_aux
  · exact wf_chain (s.ps_wf) ⟨trivial,(Aux.wf_embed _).mpr ⟨trivial,checker.wf⟩⟩
  · intro m U σ
    exact sat_chain (m := m) (valid hg m U σ)

end Scheme
end
end SIT.Sharp.Axiom
