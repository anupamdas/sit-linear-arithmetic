import Equiv.Bounded
import SIT.FragPresentation
import SIT.ModelSound
import SIT.Canonical

/-! The converse transfer of arbitrary-term bounded induction,
and the exact model and theorem comparison for H. -/
namespace SIT.Presentation
open Functional Semantics Form FragPresentation
variable {D : Type} {R : Ops D} {M : Str D}

theorem uniform_eval_support (t : Term) :
    ∃ n, ∀ {X : Type} (R : Ops X) σ τ, Agree n σ τ → R.eval σ t = R.eval τ t := by
  induction t with
  | zero | one => exact ⟨0,fun {_} _ _ _ _ => rfl⟩
  | var j => exact ⟨j+1,fun {_} _ _ _ e => e _ (Nat.lt_succ_self _)⟩
  | succ t ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun {_} R σ τ e => by simp only [Ops.eval,h R σ τ e]⟩
  | add t u ih jh | mul t u ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := jh
    exact ⟨max n m,fun {_} R σ τ e => by simp only [Ops.eval,
      h R σ τ (e.weaken (Nat.le_max_left _ _)),g R σ τ (e.weaken (Nat.le_max_right _ _))]⟩

theorem uniform_support (a : Formula) :
    ∃ n, ∀ {X : Type} (R : Ops X) σ τ, Agree n σ τ → (R.sat σ a ↔ R.sat τ a) := by
  induction a with
  | eq t u | le t u =>
    obtain ⟨n,h⟩ := uniform_eval_support t
    obtain ⟨m,g⟩ := uniform_eval_support u
    exact ⟨max n m,fun {_} R σ τ e => by simp only [Ops.sat,
      h R σ τ (e.weaken (Nat.le_max_left _ _)),g R σ τ (e.weaken (Nat.le_max_right _ _))]⟩
  | imp a b ih jh | iff a b ih jh =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := jh
    exact ⟨max n m,fun {_} R σ τ e => by simp only [Ops.sat,
      h R σ τ (e.weaken (Nat.le_max_left _ _)),g R σ τ (e.weaken (Nat.le_max_right _ _))]⟩
  | neg a ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun {_} R σ τ e => not_congr (h R σ τ e)⟩
  | all x a ih | ex x a ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n,fun {_} R _ _ e => by simp only [Ops.sat,fun v => h R _ _ (e.update x v)]⟩
  | ball x t a ih | bex x t a ih =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨m,g⟩ := uniform_eval_support t
    refine ⟨max n m,fun {_} R σ τ e => ?_⟩
    simp only [Ops.sat,fun v => h R _ _ ((e.weaken (Nat.le_max_left _ _)).update x v),
      fun v => g R _ _ ((e.weaken (Nat.le_max_right _ _)).update x v)]


theorem interval_matrix (h : R.Discrete) (a : Formula) (ba : a.bounded = true)
    (x : Nat) (σ : Val D) (target : D) :
    ∃ (b : Fm) (τ : Val D), Good b ∧
      ∀ d, R.graphs.sat (set τ 0 d) b ↔ (R.le d target → R.sat (set σ x d) a) := by
  obtain ⟨n,hs⟩ := uniform_support a
  let ρ := fun j => if j = x then 0 else if j < n then j+5 else 5
  have low : Below (n+6) ρ := by
    refine ⟨by omega,?_⟩
    intro y
    unfold ρ active
    by_cases e : y = x <;> by_cases f : y < n <;> simp [e,f] <;> omega
  let π := fun j => if j < n then σ j else σ 0
  obtain ⟨c,hc⟩ := formula_bound h (set π x target) a ba
  let τ := fun j : Nat => if j = 2 then c else if j = 3 then R.one else if j = 4 then target else σ (j-5)
  have f := matrix_good low a ba
  refine ⟨.imp (.atom (.le 0 4)) (matrix ρ (n+6) a),τ,?_,?_⟩
  · simp [Good,vars,Atom.vars,bounded,f.1,f.2]
  intro d
  have e : (set τ 0 d) ∘ ρ = set π x d := by
    funext j
    by_cases v : j = x <;> by_cases w : j < n <;> simp [ρ,v,w,π,τ,Semantics.set]
  change (R.le d target → _) ↔ _
  refine imp_congr_ctx Iff.rfl (fun hd => ?_)
  have g : Major R π π := fun _ => h.refl _
  have u := hc (g.update x hd) (h.refl c)
  rw [← e] at u
  rw [matrix_sat low (show set τ 0 d 3 = R.one from rfl) _ ba u,e]
  exact hs R _ _ ((show Agree n π σ from fun j hj => by simp [π,hj]).update x d)

theorem induction_iff (h : R.Discrete) :
    R.graphs.Induction ↔ R.Induction := by
  refine ⟨?_,fun u => u.graphs⟩
  intro hi a ba x σ start step target
  obtain ⟨b,τ,g,e⟩ := interval_matrix h a ba x σ target
  have I := hi b g.1 g.2 τ
  have erase (u v : D) :
      R.graphs.sat (set (set τ 1 u) 0 v) b ↔ R.graphs.sat (set τ 0 v) b := by
    apply R.graphs.sat_free
    intro k hk
    have hne : k ≠ 1 := by
      intro he
      subst k
      exact hk (Form.fresh_of_not_mem_vars g.2)
    simp only [Semantics.set,if_neg hne]
  simp only [Form.inductionAx, Form.eq, Str.sat, Str.sat_conj, Str.atomic,
    set_self, set_other (by decide : 1 ≠ 0), erase,e] at I
  refine I ⟨?_,?_⟩ target (h.refl target)
  · rintro v (e : v = R.zero) _
    exact e.symm ▸ start
  · intro v hv w f hw
    change R.succ v = w at f
    subst w
    exact step v (hv _ rfl (h.trans ((h.le_iff _ _).mpr ⟨R.one,rfl⟩) hw))

theorem h_expansion [Nonempty D] :
    M.Models Arithmetic.base ∧ M.Induction ↔
      ∃ R : Ops D, R.graphs = M ∧ R.Discrete ∧ R.Induction := by
  constructor
  · rintro ⟨hb,hi⟩
    obtain ⟨R,rfl,h⟩ := functional (ringOps hb)
    exact ⟨R,rfl,h,(induction_iff h).mp hi⟩
  · rintro ⟨R,rfl,h,g⟩
    exact ⟨h.models,g.graphs⟩

theorem h_provable_iff {a : Fm} (hw : a.WF) :
    Provable Arithmetic.base a ↔
      ∀ {X : Type} (R : Ops X), R.Discrete → R.Induction → ∀ σ, R.sat σ (translate a) := by
  constructor
  · intro p X R h g σ
    exact (translate_sat R σ a).mpr (Str.sound h.models g.graphs p σ)
  · intro f
    apply Canon.complete hw
    intro X _ M hb hi σ
    obtain ⟨R,rfl,h,g⟩ := h_expansion.mp ⟨hb,hi⟩
    exact (translate_sat R σ a).mp (f R h g σ)

end SIT.Presentation
