import SIT.FragCalcReplayBlocks
import SIT.FragCalcModelTemplate
import SIT.Patterns

/-!
# Applying a fixed implication chain in an internal proof

The proof comes from a standard template, its bodies are arbitrary
internal words, and premises can be existing lines in the current
ordinary proof. The number of implications is the length of the fixed
template, never the length of a nonstandard proof or expression.
-/

namespace SIT.FragCalc.Stable
open FragModal FragModal.Replay FragModal.Model FragCheck.Pattern
open Patterns (chain)

variable {T : Theory} {m : Model T} {hp : T.Positive} {g : Syntax m} {P : Type} {f : P → m.R.Word} {q a : m.R.Word}
    {A : Form P} {ps : List (Form P)} {C D E : Nat}

theorem compound (m : Model T) (x : m.D) (i j : Nat) :
    power m.R (power m.R x i) j = power m.R x (i*j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [power,ih,Nat.mul_succ,power_add]

theorem cost_base (C : Nat) (a : m.R.Word) :
    m.M.le (m.R.emb 16) (power m.R (FragModal.Replay.weight m a) (C+1)) := by
  have hw : m.M.le (m.R.emb 16) (FragModal.Replay.weight m a) :=
    m.R.le_mul_of_pos_left _ ((m.R.pos_iff _).mpr a.scale_ne)
  rw [power]
  refine m.R.trans hw (m.R.le_mul_of_pos_left _ ?_)
  have one := m.R.trans ((m.R.le _ _).mpr (by decide : 1 ≤ 16)) hw
  have mono := power_mono (R := m.R) one C
  rw [power_one] at mono
  exact (m.R.pos_iff _).mpr ((m.R.one_le_iff _).mp mono)

theorem line_cost (hf : ∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (A : Form P) :
    m.M.le (FragModal.Replay.weight m (print hp f A)) (power m.R (FragModal.Replay.weight m a) ((C+1)*(A.len+1))) := by
  rw [← compound,power]
  exact m.R.mul_le_mul (print_bound hp (cost_base _ _) hf A) (cost_base _ _)

/-- Cost of discharging a fixed list of implications after printing
the template proof. Each residual formula is charged separately. -/
def charge (A : Form P) (C D : Nat) : List (Form P) → Nat
  | [] => 0
  | _ :: tail => (D + (C+1) * ((chain tail A).len+1)) + charge A C D tail

theorem discharge (c : Closed hp g) (hf : ∀ i, g.form (f i))
    (hc : ∀ i, (m.stream hp).clean (f i))
    (hs : ∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1)))
    (h : Emits hp (g.labels hp) E q a (print hp f (chain ps A)))
    (facts : ∀ B ∈ ps, Available hp (g.labels hp) D q a (print hp f B)) :
    Emits hp (g.labels hp) (E + charge A C D ps) q a (print hp f A) := by
  induction ps generalizing E with
  | nil => exact h
  | cons B ps ih =>
    have hb := facts B (by simp)
    change Emits hp (g.labels hp) E q a (arrow hp (g.labels hp) (print hp f B) (print hp f (chain ps A))) at h
    have step := h.apply hb (c.print_form hf (chain ps A)) (print_clean hc _) (line_cost (hp := hp) hs _)
    have all := ih step (fun b hm => facts b (List.mem_cons_of_mem _ hm))
    rw [charge,← Nat.add_assoc,← Nat.add_assoc]
    exact all

def Rate (hp : T.Positive) (C D E : Nat) (ps : List (Form P)) (A : Form P) :=
  ∀ {m : Model T} {g : Syntax m}, Closed hp g → ∀ {q a : m.R.Word} {f : P → m.R.Word}, Good hp (g.labels hp) q →
    (∀ i, g.form (f i)) → (∀ i, (m.stream hp).clean (f i)) →
    (∀ i, m.M.le (f i).scale (power m.R (FragModal.Replay.weight m a) (C+1))) →
    (∀ B ∈ ps, Available hp (g.labels hp) D q a (print hp f B)) →
    Emits hp (g.labels hp) E q a (print hp f A)

theorem Fits.emit (h : Fits hp.hasWords (chain ps A)) (C D : Nat) : ∃ E, Rate hp C D E ps A := by
  obtain ⟨k,e⟩ := h
  refine ⟨(C+1)*k + charge A C D ps,?_⟩
  intro m g c q a f hq hf hc hs facts
  obtain ⟨w,hw,acc⟩ := e m g c _ f (cost_base C a) hf hc hs
  rw [compound] at hw
  exact discharge c hf hc hs (Emits.proof hq acc hw) facts

variable (hp)

theorem fits_chain {P : Type} (ps : List (Form P)) (A : Form P)
    (h : Provable T.allowed T.axioms (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
    Stable.Fits hp.hasWords (chain (ps.map (·.subst (pass W v))) (A.subst (pass W v))) := by
  obtain ⟨names,g⟩ := Stable.template hp.hasWords h v
  refine ⟨names,?_⟩
  intro W hw
  have he : (chain ps A).subst (pass W v) =
      chain (ps.map (·.subst (pass W v))) (A.subst (pass W v)) := by
    clear h g
    induction ps with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  rw [← he]
  exact g W hw

/-- Only the *initial fixed* proof is used to select the variables for
wrapping. The exponent works on all model words for that wrapping. -/
theorem emit_template (h : Provable T.allowed T.axioms (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      ∀ C D, ∃ E, Rate hp C D E (ps.map (·.subst (pass W v))) (A.subst (pass W v)) := by
  obtain ⟨names,g⟩ := fits_chain hp ps A h v
  exact ⟨names,fun W hw C D => (g W hw).emit (hp := hp) C D⟩

end SIT.FragCalc.Stable

namespace SIT.FragCalc.Stable
open FragModal
open Patterns (chain)

variable {T : Theory} (hp : T.Positive) {P : Type} {ps : List (Form P)} {A : Form P}

/-- Semantic compilation with a finite list of assumptions. Neither
    the induction scheme nor its interpretation mentions a hole. -/
theorem emit_semantic [Aux.Index P] (wf : (chain ps A).WF)
    (sem : ∀ (m : Model T) (U : P → m.D → Prop) (σ : Semantics.Val m.D),
      Aux.sat m.M U σ (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      ∀ C D, ∃ E, Rate hp C D E (ps.map (·.subst (pass W v))) (A.subst (pass W v)) := by
  apply emit_template hp _ v
  exact complete_aux T.wf wf fun M hb hi => sem (Model.ofModels M hb hi)

theorem rewrap_fits {W : List Nat} (v : Nat) (wf : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Fits hp.hasWords ((A.subst (pass W v)).iff ((fol P).prefix W (A.subst (pass W v)))) :=
  (Stable.rewrap_iff v wf hf).fits hp

theorem rewrap_at_fits {W : List Nat} (v t : Nat) (wf : A.WF) (hf : ∀ x ∈ W, A.Fresh x) :
    Fits hp.hasWords (((fol P).atVar v (A.subst (pass W v)) t).iff
      ((fol P).slot W v (A.subst (pass W v)) t)) :=
  (Stable.rewrap_at v t wf hf).fits hp

theorem rewrap_context_fits {W : List Nat} {R : Type} (v : Nat)
    (outer : Form R) (houter : outer.WF) (inner : R → Form P) (hwf : ∀ i, (inner i).WF)
    (hf : ∀ i x, x ∈ W → (inner i).Fresh x) :
    Fits hp.hasWords ((outer.subst (fun i => (fol P).atVar v ((inner i).subst (pass W v)))).iff
      (outer.subst (fun i => (fol P).slot W v ((inner i).subst (pass W v))))) :=
  (Stable.rewrap_context v outer houter inner hwf hf).fits hp

end SIT.FragCalc.Stable
