import SIT.ModelTemplate
import SIT.ReplayBlocks
import SIT.Patterns

/-!
# Applying a fixed implication chain in an internal proof

The proof comes from a standard template, its bodies are arbitrary
internal words, and premises can be existing lines in the current
ordinary proof. The number of implications is the length of the fixed
template, never the length of a nonstandard proof or expression.
-/

namespace SIT.Stable
open Scan OrdinaryH WordReplay
open Param (Model)
open Scan.Grammar (counts)
open Patterns (chain)
open Arithmetic (base)

variable {m : Model} {P : Type} {f : P → m.R.Word} {q a : m.R.Word}
    {A : Form P} {ps : List (Form P)} {C D E : Nat}

theorem compound (m : Model) (x : m.D) (i j : Nat) :
    power m (power m x i) j = power m x (i*j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [power,ih,Nat.mul_succ,power_add]

theorem cost_base (C : Nat) (a : m.R.Word) :
    m.M.le (m.R.emb 16) (power m (ModelMark.weight m a) (C+1)) := by
  have hw := ModelMark.word_one (m := m) (a ⋄ (m.R.stream m.ind).sep)
  exact m.R.trans (Semantics.RingOps.Word.right_le_cat_scale m.ind a (m.R.stream m.ind).sep)
    (ModelMark.power_ge hw C)

theorem line_cost (hf : ∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1)))
    (A : Form P) :
    m.M.le (ModelMark.weight m (print f A)) (power m (ModelMark.weight m a) ((C+1)*(A.len+1))) := by
  rw [← compound,power]
  exact m.R.mul_le_mul (print_bound (cost_base _ _) hf A) (cost_base _ _)

/-- Cost of discharging a fixed list of implications after printing
the template proof. Each residual formula is charged separately. -/
def charge (A : Form P) (C D : Nat) : List (Form P) → Nat
  | [] => 0
  | _ :: tail => (D + (C+1) * ((chain tail A).len+1)) + charge A C D tail

theorem discharge (hf : ∀ i, counts.form m (f i))
    (hs : ∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1)))
    (h : Emits (labels m) E q a (print f (chain ps A)))
    (facts : ∀ B ∈ ps, Available (labels m) D q a (print f B)) :
    Emits (labels m) (E + charge A C D ps) q a (print f A) := by
  induction ps generalizing E with
  | nil => exact h
  | cons B ps ih =>
    have hb := facts B (by simp)
    change Emits (labels m) E q a (arrow (labels m) (print f B) (print f (chain ps A))) at h
    have step := h.apply hb (form hf (chain ps A)) (print_clean hf _) (line_cost hs _)
    have all := ih step (fun b hm => facts b (List.mem_cons_of_mem _ hm))
    rw [charge,← Nat.add_assoc,← Nat.add_assoc]
    exact all

def Rate (C D E : Nat) (ps : List (Form P)) (A : Form P) :=
  ∀ {m : Model} {q a : m.R.Word} {f : P → m.R.Word}, Good (labels m) q →
    (∀ i, counts.form m (f i)) →
    (∀ i, m.M.le (f i).scale (power m (ModelMark.weight m a) (C+1))) →
    (∀ B ∈ ps, Available (labels m) D q a (print f B)) →
    Emits (labels m) E q a (print f A)

theorem Fits.emit (h : Fits (chain ps A)) (C D : Nat) : ∃ E, Rate C D E ps A := by
  obtain ⟨k,e⟩ := h
  refine ⟨(C+1)*k + charge A C D ps,?_⟩
  intro m q a f hq hf hs facts
  obtain ⟨w,hw,acc⟩ := e m _ f (cost_base C a) hf hs
  rw [compound] at hw
  exact discharge hf hs (Emits.proof hq acc hw) facts

theorem fits_chain {P : Type} (ps : List (Form P)) (A : Form P)
    (h : Provable Arithmetic.base (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
    Stable.Fits (chain (ps.map (·.subst (pass W v))) (A.subst (pass W v))) := by
  obtain ⟨names,g⟩ := Stable.template h v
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
theorem emit_template (h : Provable base (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      ∀ C D, ∃ E, Rate C D E (ps.map (·.subst (pass W v))) (A.subst (pass W v)) := by
  obtain ⟨names,g⟩ := fits_chain ps A h v
  exact ⟨names,fun W hw C D => (g W hw).emit C D⟩

end SIT.Stable
