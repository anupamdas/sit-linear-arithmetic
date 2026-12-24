import SIT.FragCheckBinary
import SIT.FragModalBinaryPrint

/-!
# Wrapping a parent certificate after selecting the proof

The variables to close are chosen from the fixed derivation only. The
last step moves the parent's prefix under the equality-mediated uses
of the predicate in the certificate, including its uniqueness clause.
-/
namespace SIT.FragPositive.Binary
open FragNode Semantics Form FragCalc FragModal.Model
open Patterns (chain)
open NodeCert (cert cert_wf)
open FragName.Templates (arg prev)
noncomputable section
variable {i : Nat}

theorem cert_sub {P Q : Type} (f : Fm) (A : Nat → Form P) (g : P → Nat → Form Q) :
    (cert f A).subst g = cert f (fun j => (A j).subst g) := by
  simp only [cert,ex,conj,Form.eq,subst,subst_embed]

theorem leaf_sub {P Q : Type} (f : Fm) (j : P) (g : P → Nat → Form Q) :
    (cert f (hole j)).subst g = cert f (g j) := cert_sub _ _ _

def Need.slot (n : Need) (W : List Nat) : F :=
  cert n.field.graph.body (arg (prev W n.side))

def Transfer.assumptions (r : Transfer) (W : List Nat) : List F :=
  readCert W false :: readCert W true :: r.needs.map (·.slot W)

def Transfer.output (r : Transfer) (W : List Nat) :=
  cert r.result.graph.body (arg (wrapped W r.tag))

theorem Transfer.output_print (r : Transfer) {S : FragModal.Theory} {m : FragModal.Model S}
    (hp : S.Positive) (W : List Nat) (h : (FragScan.Grammar.slots r.tag).length = 2)
    (f : Bool → m.R.Word) :
    print hp f (r.output W) =
      line hp r.result.graph.body
        (combine hp W r.tag (print hp f (prev W false)) (print hp f (prev W true))) := by
  rw [Transfer.output,FragName.Templates.arg,line_print,print_body hp W r.tag h]

theorem Need.slot_print (n : Need) {S : FragModal.Theory} {m : FragModal.Model S}
    (hp : S.Positive) (W : List Nat) (f : Bool → m.R.Word) :
    print hp f (n.slot W) = line hp n.field.graph.body (print hp f (prev W n.side)) :=
  line_print hp _ _ _

theorem post_chain (ps : List F) {A B : F}
    (h : FragCalc.Stable (T i).allowed (T i).axioms (imp A B)) :
    FragCalc.Stable (T i).allowed (T i).axioms (imp (chain ps A) (chain ps B)) := by
  induction ps with
  | nil => exact h
  | cons p _ ih => exact (FragCalc.Stable.core _ _ _).post ih p

theorem Transfer.wrap (r : Transfer) {W : List Nat} (hw : 0 ∉ W) :
    FragCalc.Stable (T i).allowed (T i).axioms
      (imp (r.goal.subst (pass W 0)) (r.output W)) := by
  have e := FragCalc.Stable.rewrap_context (ι := (T i).allowed) (b := (T i).axioms)
    (W := W) 0 (cert r.result.graph.body (hole false))
    (cert_wf r.result.graph.wf (fun _ => trivial)) (fun _ => raw r.tag)
    (fun _ => raw_wf _) (fun _ j hj => raw_fresh _ (fun h => hw (h ▸ hj)))
  rw [leaf_sub,leaf_sub] at e
  rw [Transfer.goal,cert_sub]
  exact (FragCalc.Stable.modal _ _ Bool).eqv_fwd e

theorem Transfer.stable (r : Transfer) (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      FragCalc.Stable (T i).allowed (T i).axioms (chain (r.assumptions W) (r.output W)) := by
  obtain ⟨xs,h⟩ := FragCalc.stable_template (r.proof hi) 0
  refine ⟨xs,?_⟩
  intro W hw cover
  have g := h W cover
  have e (l : List F) : (chain l r.goal).subst (pass W 0) =
      chain (l.map (·.subst (pass W 0))) (r.goal.subst (pass W 0)) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  have sub (n : Need) : n.read.subst (pass W 0) = n.slot W := by
    rw [Need.read,leaf_sub]
    rfl
  have u : r.inputs.map (·.subst (pass W 0)) = r.assumptions W := by
    simp only [inputs,assumptions,List.map_cons,checked_subst,List.map_map,Function.comp_def,sub]
  rw [e,u] at g
  exact (post_chain (i := i) _ (r.wrap (i := i) hw)).mp g

theorem Transfer.rate (r : Transfer) (hi : 1 ≤ i) (hp : (T i).Positive) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, FragCalc.Stable.Rate hp C D E (r.assumptions W) (r.output W) := by
  obtain ⟨xs,h⟩ := r.stable hi
  exact ⟨xs,fun W hw cover => ((h W hw cover).fits hp).emit⟩

end
end SIT.FragPositive.Binary
