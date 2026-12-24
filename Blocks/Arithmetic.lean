import Blocks.Calculus

/-!
# The relational and functional polynomial induction schemes

The old length graph and MSP law are used throughout. Correctness of
lengthF in a functional structure is explicitly a hypothesis in the
direction that needs it.
-/

namespace Blocks
open SIT SIT.Form SIT.FragPresentation SIT.FragLengthGraph SIT.Semantics
open SIT.Replay SIT.FragBuss

variable {X : Type} {M : Str X} {R : Ops X} {A : Fm}

def PInduction (R : Ops X) : Prop :=
  ∀ a : Formula, a.test 0 = true → ∀ (x : Nat) (σ : Val X),
    R.sat (set σ x R.zero) a →
    (∀ d, R.sat (set σ x (R.half d)) a → R.sat (set σ x d) a) →
    ∀ d, R.sat (set σ x d) a

structure RelModels (M : Str X) : Prop where
  fixed : M.Models base
  instances : ∀ a, PindAx a → M.Valid a

theorem halfTest_iff (h : R.Basic) (σ : Val X) :
    R.graphs.sat σ halfTest ↔ σ 0 = R.half (σ 1) := by
  simp only [halfTest,Instr.guard,Form.eq,Str.sat,Str.atomic,Functional.Ops.graphs,
    set_self,set_other (by decide : 0 ≠ 4),set_other (by decide : 1 ≠ 4),h.half_iff]
  exact ⟨fun e => Classical.or_iff_not_imp_left.mpr (e _ rfl),
    by rintro e v rfl he; exact e.resolve_left he⟩

theorem pind_sat (h : R.Basic) (hf : 1 ∉ A.vars) (σ : Val X) :
    R.graphs.sat σ (pind A) ↔
      (R.graphs.sat (set σ 0 R.zero) A ∧
        (∀ d, R.graphs.sat (set σ 0 (R.half d)) A → R.graphs.sat (set σ 0 d) A)) →
        ∀ d, R.graphs.sat (set σ 0 d) A := by
  have erase (u v : X) :
      R.graphs.sat (set (set σ 1 u) 0 v) A ↔ R.graphs.sat (set σ 0 v) A := by
    apply R.graphs.sat_free
    intro k hk
    have hne : k ≠ 1 := by
      intro e
      subst k
      exact hk (Form.fresh_of_not_mem_vars hf)
    simp only [Semantics.set,if_neg hne]
  simp only [pind,Form.eq,Str.sat,Str.sat_conj,Str.atomic,halfTest_iff h,
    set_self,set_other (by decide : 1 ≠ 0), erase]
  constructor
  · rintro f ⟨i,s⟩
    apply f
    constructor
    · rintro v (e : v = R.zero)
      exact e.symm ▸ i
    · intro v j w e
      exact e.symm ▸ s v (j _ rfl)
  · rintro f ⟨i,s⟩
    exact f ⟨i _ rfl,fun d g => s d (by rintro v rfl; exact g) d rfl⟩

theorem models_iff (h : R.Basic) (hl : Means R lengthF) :
    RelModels R.graphs ↔ PInduction R := by
  constructor
  · intro m a ha x σ start step
    obtain ⟨b,τ,hb,hw,hf,u⟩ := induction_matrix FragU.cleanLength h hl a ha x σ
    have e := (pind_sat h hf τ).mp (m.instances _ ⟨b,hb,hw,hf,rfl⟩ τ)
    simp only [u] at e
    exact e ⟨start,step⟩
  · intro p
    refine ⟨models_extension _ h hl,?_⟩
    rintro _ ⟨b,hb,_,hf,rfl⟩ σ
    obtain ⟨a,ha,_,u⟩ := admitted_matrix h hl hb
    rw [pind_sat h hf]
    simp only [u]
    exact fun g => p a ha 0 σ g.1 g.2

theorem expansion [Nonempty X] :
    RelModels M ↔ ∃ R : Ops X, R.graphs = M ∧ R.Basic ∧ Means R lengthF ∧ PInduction R := by
  constructor
  · intro m
    obtain ⟨R,rfl,h,hl⟩ := expand m.fixed FragU.cleanLength.free
    exact ⟨R,rfl,h,hl,(models_iff h hl).mp m⟩
  · rintro ⟨R,rfl,h,hl,hm⟩
    exact (models_iff h hl).mpr hm

theorem valid_ax (h : RelModels M) (ha : S.ax A) : M.Valid A := by
  rcases ha with hp|hp
  · exact FragCalc.sound h.fixed (fun _ ha => by contradiction) (FragCalc.Provable.ax hp)
  · exact h.instances A hp

theorem sound (h : RelModels M) (p : Proves S A) : M.Valid A := by
  have deriv {l : List Fm} (d : Derivation S [] l) : M.Models l := by
    induction d with
    | nil => intro _ ha; cases ha
    | @snoc u a _ step ih =>
      intro z hz
      rcases List.mem_append.mp hz with hm | hm
      · exact ih z hm
      cases List.mem_singleton.mp hm
      rw [List.nil_append] at step
      cases step with
      | ax ha => exact valid_ax h ha
      | mp ha hi => exact fun σ => ih _ hi σ (ih _ ha σ)
      | gen i ha => exact fun σ v => ih _ ha (set σ i v)
  obtain ⟨l,d⟩ := p
  exact deriv d _ (by simp)

theorem standard_models : RelModels standard.graphs := by
  apply (models_iff standard_basic standard_length).mpr
  intro a _ x σ z s d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases e : d = 0
    · exact e.symm ▸ z
    · exact s d (ih (d / 2) (Nat.div_lt_self (by omega) (by decide)))

theorem consistent : ¬Proves S bot :=
  fun p => sound standard_models p (fun _ => 0) (fun _ => rfl)

end Blocks
