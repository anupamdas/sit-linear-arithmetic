import SIT.FragGuardedConcrete

/-!
# One proof algorithm on all first-level functional models

Ordinary syntax and the guarded matrix test can be run at any fixed
standard rank even in a model that only supplies first-level induction.
The finite list of base axioms is a parameter of the matcher. We prove
agreement with the target theory's existing matcher whenever its full
model hypotheses hold.
-/
namespace SIT.FragU.Checker
open FragBuss FragTable FragCheck.Pattern FragPresentation Words
open ModelSchema (Kind Expr Query extend axioms)
noncomputable section

abbrev Exam := (m : Model) → Syntax m.h.toGraphModel
abbrev Labels := (m : Model) → Lines.Labels m.R.Word

def run (b : List Fm) (G : Exam) (m : Model)
    (w : m.R.Word) (ρ : Nat → m.R.Word) : Query → Prop
  | .bind k p => ∃ a : m.R.Word, m.M.le a.code w.code ∧
    test (G m) k a ∧ run b G m w (extend ρ a) p
  | .either p q => run b G m w ρ p ∨ run b G m w ρ q
  | .both p q => run b G m w ρ p ∧ run b G m w ρ q
  | .different i j => ρ i ≠ ρ j
  | .matchWord e => expr (FragBuss.positive (Nat.le_refl 1)) m.h.toGraphModel ρ e = w
  | .basic => ∃ A ∈ b, m.R.word (word A) = w

def labels (b : List Fm) (G : Exam) : Labels := fun m =>
  ⟨(G m).form,fun w => run b G m w (fun _ => m.R.word []) axioms,
    (G m).name,m.R.word [.imp],m.R.word [.all]⟩

def tests (L : Fm) (i : Nat) : Exam := fun m =>
  ⟨FragScan.Grammar.tallies.form m,fun w => w.isName,FragCheck.Guarded.matrix m L i⟩

def codes (E : Labels) (m : Model) (p a : m.D) :=
  ∃ u v : m.R.Word, u.code = p ∧ v.code = a ∧ m.stream.accept (E m) u v

def check (L : Fm) (i : Nat) := codes (labels (extension L) (tests L i))

section Agreement
open FragCheck.GuardBridge
variable {D : Type} {R : Ops D} {i : Nat} {L : Fm} (H : R.Models i) (hi : 1 ≤ i)
    (cl : Clean L) (hl : Means R L)

private theorem expression (ρ : Nat → H.ring.Word) (e : Expr) :
    expr (FragBuss.positive (Nat.le_refl 1)) (FragCheck.Concrete.model H hi).h.toGraphModel ρ e =
    expr (pos cl.wf hi) (model H cl hl) ρ e := by
  induction e with
  | arg | lit => rfl
  | tag t e ih =>
    rw [expr,expr,ih]
    rfl
  | cat a b ia ib =>
    rw [expr,expr,ia,ib]

theorem run_eq (w : H.ring.Word) (ρ : Nat → H.ring.Word) (q : Query) :
    run (extension L) (tests L i) (FragCheck.Concrete.model H hi) w ρ q ↔
    FragCheck.Pattern.run (pos cl.wf hi) (FragCheck.GuardBridge.tests H hi cl hl) w ρ q := by
  induction q generalizing ρ with
  | bind k p ih =>
    refine exists_congr fun a => and_congr Iff.rfl (and_congr ?_ (ih (extend ρ a)))
    cases k <;> rfl
  | either p q ip iq => exact or_congr (ip ρ) (iq ρ)
  | both p q ip iq => exact and_congr (ip ρ) (iq ρ)
  | different | basic => rfl
  | matchWord e => rw [run,FragCheck.Pattern.run,expression H hi cl hl]

theorem labels_eq :
    labels (extension L) (tests L i) (FragCheck.Concrete.model H hi) =
    FragCheck.GuardBridge.labels H hi cl hl := by
  have ax : (fun w => run (extension L) (tests L i) (FragCheck.Concrete.model H hi) w
      (fun _ => H.ring.word []) axioms) =
      (FragCheck.GuardBridge.tests H hi cl hl).ax (pos cl.wf hi) :=
    funext fun w => propext (run_eq H hi cl hl w _ _)
  exact congrArg (fun z => Lines.Labels.mk (FragCheck.Concrete.form H hi) z
    (FragCheck.Concrete.name H) (H.ring.word [.imp]) (H.ring.word [.all])) ax

theorem check_eq (p a : D) :
    check L i (FragCheck.Concrete.model H hi) p a ↔
    FragCheck.GuardBridge.check H hi cl hl p a := by
  unfold check codes
  rw [labels_eq H hi cl hl]
  rfl

end Agreement
end
end SIT.FragU.Checker
