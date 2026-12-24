import Equiv.Arithmetic
import SIT.Structural

/-! Composition through all first-order connectives. The compilation of
arbitrary statements uses one existential majorant at each atomic test.
The bounded induction transfer itself uses the stronger interval lemma. -/
namespace SIT.Presentation
open Functional Semantics Form FragPresentation
variable {D : Type} {R : Ops D} {σ : Val D} {k z : Nat} {ρ : Nat → Nat}

theorem graph_sound (h : Below k ρ) (hz : z < k) (o : σ 3 = R.one) (t : Term)
    (u : R.graphs.sat σ (graph ρ k z t)) : σ z = R.eval (σ ∘ ρ) t := by
  induction t generalizing k z σ with
  | var x => exact Eq.symm u
  | zero => exact u
  | one => exact (Eq.symm u).trans o
  | succ t ih =>
    have e := h.1
    rw [graph,below_sat R _ _ e] at u
    obtain ⟨v,_,r⟩ := u
    obtain ⟨a,b⟩ := (Str.sat_conj ..).mp r
    have d := ih (h.mono (Nat.le_succ _)) (Nat.lt_succ_self k)
      (by rwa [set_other (by omega : 3 ≠ k)]) a
    rw [set_self,h.set_eq (Nat.le_refl k)] at d
    rw [Str.sat,Str.atomic,set_self,set_other (Nat.ne_of_lt hz),d] at b
    exact Eq.symm b
  | add s t ih jh | mul s t ih jh =>
    have e := h.1
    rw [graph,below_sat R _ _ e] at u
    obtain ⟨v,_,r⟩ := u
    obtain ⟨a,b⟩ := (Str.sat_conj ..).mp r
    have d := ih (h.mono (Nat.le_succ _)) (Nat.lt_succ_self k)
      (by rwa [set_other (by omega : 3 ≠ k)]) a
    rw [set_self,h.set_eq (Nat.le_refl k)] at d
    rw [below_sat R _ _ (by omega : 5 ≤ k+1)] at b
    obtain ⟨w,_,r'⟩ := b
    obtain ⟨a',b'⟩ := (Str.sat_conj ..).mp r'
    have g := jh (h.mono (show k ≤ k+2 by omega)) (Nat.lt_succ_self (k+1))
      (by rwa [set_other (by omega : 3 ≠ k+1),set_other (by omega : 3 ≠ k)]) a'
    rw [set_self,h.set_eq (Nat.le_succ k),h.set_eq (Nat.le_refl k)] at g
    simp only [Str.sat,Str.atomic,set_self,set_other (Nat.ne_of_lt hz),set_other (by omega : k ≠ k+1),
      set_other (by omega : z ≠ k+1),d,g] at b'
    exact Eq.symm b'

theorem let_sound (h : Below k ρ) (o : σ 3 = R.one) (t : Term)
    (b : Fm) (u : R.graphs.sat σ (letTerm ρ k t b)) :
    R.graphs.sat (set σ k (R.eval (σ ∘ ρ) t)) b := by
  have e := h.1
  rw [letTerm,below_sat R _ _ e] at u
  obtain ⟨v,_,r⟩ := u
  obtain ⟨a,b⟩ := (Str.sat_conj ..).mp r
  have d := graph_sound (h.mono (Nat.le_succ _)) (Nat.lt_succ_self k)
    (R := R) (by rwa [set_other (by omega : 3 ≠ k)]) t a
  rw [set_self,h.set_eq (Nat.le_refl k)] at d
  exact d ▸ b

theorem clearTwo (h : Below k ρ) (c : D) : (set σ 2 c) ∘ ρ = σ ∘ ρ := by
  funext j
  have e := (h.2 j).1
  unfold active at e
  exact set_other (show ρ j ≠ 2 by omega) _ _

theorem bound_close (h : Below k ρ) (o : σ 3 = R.one) (hr : R.Discrete)
    (a : Formula) (ba : a.bounded = true) (p : R.sat (σ ∘ ρ) a) :
    R.graphs.sat σ (ex 2 (matrix ρ k a)) := by
  obtain ⟨c,e⟩ := formula_bound hr (σ ∘ ρ) a ba
  rw [Str.sat_ex]
  refine ⟨c,(matrix_sat h (R := R) (by rwa [set_other (by decide : 3 ≠ 2)]) a ba ?_).mpr ?_⟩
  · rw [clearTwo h,set_self]
    exact e (fun _ => hr.refl _) (hr.refl _)
  · rw [clearTwo h]; exact p

def Compiled (ρ : Nat → Nat) (a : Formula) :=
  ∃ b : Fm, b.WF ∧ ∀ {D : Type} (R : Ops D) (σ : Val D), R.Discrete →
    σ 3 = R.one → (R.graphs.sat σ b ↔ R.sat (σ ∘ ρ) a)

theorem atomCompiled (h : Below k ρ) (s t : Term) :
    Compiled ρ (.eq s t) ∧ Compiled ρ (.le s t) := by
  constructor
  · refine ⟨ex 2 (matrix ρ k (.eq s t)),show (matrix ρ k (.eq s t)).WF from bounded_wf (matrix_good h (.eq s t) rfl).1,?_⟩
    intro D R σ hr o
    refine ⟨?_,bound_close h o hr _ rfl⟩
    rw [Str.sat_ex]
    rintro ⟨c,u⟩
    have e := h.1
    have y := let_sound h (R := R) (by rwa [set_other (by decide : 3 ≠ 2)]) s _ u
    have z := let_sound (h.mono (Nat.le_succ _)) (R := R)
      (by rwa [set_other (by omega : 3 ≠ k),set_other (by decide : 3 ≠ 2)]) t _ y
    simp only [Str.sat,Str.atomic,set_self,set_other (by omega : k ≠ k+1),
      h.set_eq (Nat.le_refl k),clearTwo h] at z
    exact z
  · refine ⟨ex 2 (matrix ρ k (.le s t)),show (matrix ρ k (.le s t)).WF from bounded_wf (matrix_good h (.le s t) rfl).1,?_⟩
    intro D R σ hr o
    refine ⟨?_,bound_close h o hr _ rfl⟩
    rw [Str.sat_ex]
    rintro ⟨c,u⟩
    have e := h.1
    have y := let_sound h (R := R) (by rwa [set_other (by decide : 3 ≠ 2)]) s _ u
    have z := let_sound (h.mono (Nat.le_succ _)) (R := R)
      (by rwa [set_other (by omega : 3 ≠ k),set_other (by decide : 3 ≠ 2)]) t _ y
    simp only [Str.sat,Str.atomic,set_self,set_other (by omega : k ≠ k+1),
      h.set_eq (Nat.le_refl k),clearTwo h] at z
    exact z

theorem compiled (a : Formula) (h : Below k ρ) : Compiled ρ a := by
  induction a generalizing k ρ with
  | eq s t => exact (atomCompiled h s t).1
  | le s t => exact (atomCompiled h s t).2
  | neg a ih =>
    obtain ⟨b,w,e⟩ := ih h
    exact ⟨.neg b,w,fun R σ u o => not_congr (e R σ u o)⟩
  | imp a b ih jh | iff a b ih jh =>
    obtain ⟨a',v,e⟩ := ih h
    obtain ⟨b',w,f⟩ := jh h
    first
    | refine ⟨.imp a' b',⟨v,w⟩,?_⟩
      intro D R σ u o
      exact imp_congr (e R σ u o) (f R σ u o)
    | refine ⟨.iff a' b',⟨v,w⟩,?_⟩
      intro D R σ u o
      exact iff_congr (e R σ u o) (f R σ u o)
  | all x a ih | ex x a ih =>
    obtain ⟨b,w,e⟩ := ih (h.extend x)
    have l := h.1
    first
    | refine ⟨.all k b,w,?_⟩
      intro D R σ u o
      rw [Str.sat,Ops.sat]
      apply forall_congr'
      intro d
      rw [e R _ u (by rwa [set_other (by omega : 3 ≠ k)]),h.updated]
    | refine ⟨ex k b,w,?_⟩
      intro D R σ u o
      rw [Str.sat_ex,Ops.sat]
      apply exists_congr
      intro d
      rw [e R _ u (by rwa [set_other (by omega : 3 ≠ k)]),h.updated]
  | ball x t a ih | bex x t a ih =>
    obtain ⟨b,w,e⟩ := ih (h.extend x)
    obtain ⟨g,v,f⟩ := (atomCompiled (h.extend x) (.var x) t).2
    have l := h.1
    first
    | refine ⟨.all k (.imp g b),⟨v,w⟩,?_⟩
      intro D R σ u o
      rw [Str.sat,Ops.sat]
      apply forall_congr'
      intro d
      have l' : set σ k d 3 = R.one := by rwa [set_other (by omega : 3 ≠ k)]
      rw [Str.sat,e R _ u l',f R _ u l',h.updated,Ops.sat,Ops.eval,set_self]
    | refine ⟨ex k (conj g b),⟨v,w⟩,?_⟩
      intro D R σ u o
      rw [Str.sat_ex,Ops.sat]
      apply exists_congr
      intro d
      have l' : set σ k d 3 = R.one := by rwa [set_other (by omega : 3 ≠ k)]
      rw [Str.sat_conj,e R _ u l',f R _ u l',h.updated,Ops.sat,Ops.eval,set_self]

def registers (n : Nat) (i : Nat) := if i < n then i + 5 else 5

theorem registers_low (n : Nat) : Below (n+6) (registers n) := by
  refine ⟨by omega,fun j => ?_⟩
  unfold registers active
  split <;> omega

/-- Absorb the slot for one by unrestricted graph quantification.
Both the graph translation and its well-formedness proof are uniform
over all discrete structures. -/
theorem h_graph (a : Formula) :
    ∃ b : Fm, b.WF ∧ ∀ {D : Type} (R : Ops D), R.Discrete →
      (R.graphs.Valid b ↔ ∀ σ, R.sat σ a) := by
  obtain ⟨n,g⟩ := uniform_support a
  obtain ⟨b,w,e⟩ := compiled a (registers_low n)
  refine ⟨.all 4 (.imp (.atom (.zero 4)) (.all 3 (.imp (.atom (.succ 4 3)) b))),
    ⟨trivial,trivial,w⟩,?_⟩
  intro X R h
  constructor
  · intro p σ
    let τ := fun i => σ (i-5)
    let v := set (set τ 4 R.zero) 3 R.one
    have r : R.graphs.sat v b := p τ R.zero rfl R.one h.succ_zero
    exact (g R (v ∘ registers n) σ (by
      intro j hj
      simp [v,registers,τ,hj,Semantics.set])).mp ((e R v h rfl).mp r)
  intro p τ z r u s
  change z = R.zero at r
  change R.succ z = u at s
  rw [r,h.succ_zero] at s
  exact (e R _ h (by rw [set_self,s])).mpr (p _)

theorem h_functional (a : Formula) :
    ∃ b : Fm, b.WF ∧ (Provable Arithmetic.base b ↔
      ∀ {D : Type} (R : Ops D), R.Discrete → R.Induction → ∀ σ, R.sat σ a) := by
  obtain ⟨b,w,e⟩ := h_graph a
  refine ⟨b,w,?_⟩
  constructor
  · intro p X R h g
    exact (e R h).mp (Str.sound h.models g.graphs p)
  · intro p
    apply Canon.complete w
    intro X _ M hb hi
    obtain ⟨R,rfl,h,g⟩ := h_expansion.mp ⟨hb,hi⟩
    exact (e R h).mpr (p R h g)

end SIT.Presentation
