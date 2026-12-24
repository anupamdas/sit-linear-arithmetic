import SIT.AxiomIndex
import SIT.AxiomFrame

/-! The finite axiom templates have proofs in pure extended logic over
the original arithmetic axioms. No induction involves auxiliary letters. -/

namespace SIT.AxiomFrame
open Form Semantics Scan Words NodeCert
open Param (Model)
open OrdinaryH (tests checker labels reads)
open NodeEquation
open UniformB (provAt Proves)
variable {m : Model} {U : Term → m.D → Prop} {σ : Val m.D}

namespace Term

theorem sound (t : Term) (h : ∀ p ∈ t.ps, Aux.sat m.M U σ p) :
    t.checks (val m U) ∧ ∀ d, U t d → d = (t.eval (val m U)).code := by
  induction t with
  | name i =>
    have q := chosen ((sat_cert_var (variableClass .plain) m U σ (.name i)).mp
      (h _ (List.mem_cons_self ..)))
    exact ⟨q.1.1,fun d => (q.2 d).mp⟩
  | arg i =>
    have q := chosen ((sat_cert_var (formulaClass .plain) m U σ (.arg i)).mp
      (h _ (List.mem_cons_self ..)))
    exact ⟨q.1.1,fun d => (q.2 d).mp⟩
  | matrix =>
    simp only [ps,List.forall_mem_cons] at h
    have b := chosen ((sat_cert_var (formulaClass .bounded) m U σ .matrix).mp h.1)
    have a := chosen ((sat_cert_var (formulaClass .absent) m U σ .matrix).mp h.2.1)
    exact ⟨⟨b.1.1,b.1.2.1 rfl,a.1.2.2 rfl⟩,fun d => (b.2 d).mp⟩
  | lit i =>
    refine ⟨trivial,?_⟩
    have ht := h _ (List.mem_cons_self ..)
    simp only [literal,Aux.sat,Aux.sat_embed,m.R.toStandard.num_iff,set_self] at ht
    rw [eval,m.R.word_code]
    exact ht
  | one d a ih =>
    simp only [ps,List.forall_mem_cons] at h
    obtain ⟨g,ga⟩ := h
    obtain ⟨ha,ea⟩ := ih ga
    refine ⟨ha,?_⟩
    simp only [eq1,raw1,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,Aux.sat_ctor1 m,
      set_self,set_other (by decide : 0 ≠ 2)] at g
    intro z hz
    obtain ⟨_,⟨x,rfl,e⟩,hx⟩ := g z hz
    rw [eval,← RingOps.Word.code_inj m.ind (ea _ hx)]
    exact e.symm
  | two d a b iha ihb =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append] at h
    obtain ⟨g,ga,gb⟩ := h
    obtain ⟨ha,ea⟩ := iha ga
    obtain ⟨hb,eb⟩ := ihb gb
    refine ⟨⟨ha,hb⟩,?_⟩
    simp only [eq2,raw2,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,Aux.sat_ctor m,
      set_self,set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),
      set_other (by decide : 2 ≠ 3)] at g
    intro z hz
    obtain ⟨_,_,⟨x,y,rfl,rfl,e⟩,hx,hy⟩ := g z hz
    rw [eval,← RingOps.Word.code_inj m.ind (ea _ hx),← RingOps.Word.code_inj m.ind (eb _ hy)]
    exact e.symm
  | three d a b c iha ihb ihc =>
    simp only [ps,List.forall_mem_cons,List.forall_mem_append] at h
    obtain ⟨g,⟨ga,gb⟩,gc⟩ := h
    obtain ⟨ha,ea⟩ := iha ga
    obtain ⟨hb,eb⟩ := ihb gb
    obtain ⟨hc,ec⟩ := ihc gc
    refine ⟨⟨ha,hb,hc⟩,?_⟩
    simp only [eq3,raw3,Aux.sat,Aux.sat_ex,Aux.sat_conj,Aux.sat_embed,Aux.sat_ctor3 m,
      set_self,set_other (by decide : 0 ≠ 2),set_other (by decide : 0 ≠ 3),
      set_other (by decide : 0 ≠ 4),set_other (by decide : 2 ≠ 3),
      set_other (by decide : 2 ≠ 4),set_other (by decide : 3 ≠ 4)] at g
    intro z hz
    obtain ⟨_,_,_,⟨x,y,w,rfl,rfl,rfl,e⟩,hx,hy,hw⟩ := g z hz
    rw [eval,← RingOps.Word.code_inj m.ind (ea _ hx),← RingOps.Word.code_inj m.ind (eb _ hy),
      ← RingOps.Word.code_inj m.ind (ec _ hw),assoc x y w]
    exact e.symm

end Term
namespace Scheme
open Term (val)
open Arithmetic (base)
open Patterns (chain)

noncomputable def guard (p : Nat × Nat) : List F :=
  [cert (varTest .plain) (hole (.name p.1)),cert (varTest .plain) (hole (.name p.2)),
    all 0 (imp (hole (.name p.1) 0) (neg (hole (.name p.2) 0)))]

noncomputable def ps (s : Scheme) := s.root.ps ++ s.ne.flatMap guard
noncomputable def star (s : Scheme) : F := all 0 (imp (hole s.root 0) (provAt checker).embed)

theorem guard_wf (p : Nat × Nat) : ∀ A ∈ guard p, A.WF := by
  simp only [guard,List.forall_mem_cons]
  exact ⟨var_cert_wf (variableClass .plain) _,var_cert_wf (variableClass .plain) _,
    ⟨trivial,trivial⟩,by simp⟩

theorem guard_ne {p : Nat × Nat} (h : ∀ A ∈ guard p, Aux.sat m.M U σ A) :
    val m U (.name p.1) ≠ val m U (.name p.2) := by
  simp only [guard,List.forall_mem_cons] at h
  have x := (Term.chosen ((sat_cert_var (variableClass .plain) m U σ _).mp h.1)).2
  have y := (Term.chosen ((sat_cert_var (variableClass .plain) m U σ _).mp h.2.1)).2
  have g := h.2.2.1
  simp only [Aux.sat,set_self] at g
  exact fun he => g _ ((x _).mpr rfl) ((y _).mpr (congrArg _ he))

theorem ps_wf (s : Scheme) : ∀ A ∈ s.ps, A.WF := by
  rw [ps,List.forall_mem_append]
  refine ⟨s.root.ps_wf,?_⟩
  intro A ha
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp ha
  exact guard_wf p A hp

theorem valid {s : Scheme} (hg : s.good) (m : Model) (U : Term → m.D → Prop)
    (σ : Val m.D) (h : ∀ A ∈ s.ps, Aux.sat m.M U σ A) :
    Aux.sat m.M U σ s.star := by
  rw [ps,List.forall_mem_append] at h
  obtain ⟨hc,e⟩ := s.root.sound h.1
  have hs : s.sep (val m U) := fun p hp =>
    guard_ne (fun A ha => h.2 A (List.mem_flatMap.mpr ⟨p,hp,ha⟩))
  have ha := OrdinaryH.ax (hg.2.2.2.2 _ hc hs)
  simp only [star,Aux.sat,Aux.sat_embed,reads.provAt m,set_self]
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

theorem provable {s : Scheme} (hg : s.good) : Provable base (chain s.ps s.star) := by
  apply Aux.complete
  · exact wf_chain s.ps_wf ⟨trivial,(Aux.wf_embed _).mpr ⟨trivial,checker.wf⟩⟩
  · intro D nd M hb hi U σ
    exact sat_chain (valid hg ⟨D,M,ringOps hb,hi⟩ U σ)

end Scheme
end SIT.AxiomFrame
