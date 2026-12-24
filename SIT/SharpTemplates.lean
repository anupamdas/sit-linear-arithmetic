import SIT.SharpSyntax
import SIT.FragCalcModelTemplate

/-!
# Printing stable derivations in the ordinary rank-zero checker

The exponent is selected before the model, the bound, or the words
substituted in the predicate positions. The resulting proof is a literal
word accepted by the same matcher used by the arithmetic test.
-/
namespace SIT.Sharp
open FragModal FragCalc FragCheck.Pattern
noncomputable section

/-- The general template lemmas apply to every model of the theory. -/
theorem hasWords : T0.HasWords := by
  intro m
  obtain ⟨O,hO,e,hl⟩ := World.expands m
  rw [← e]
  exact (World.mk _ O hO hl).ind

namespace Matcher
open ModelSchema (Query Expr extend)

theorem expr_eq (m : World) (ρ : Nat → m.R.Word) (e : Expr) :
    expr m ρ e = FragCheck.Pattern.expr hasWords m.target ρ e := by
  induction e with
  | arg | lit => rfl
  | tag _ _ h =>
    rw [expr,FragCheck.Pattern.expr,h]
    rfl
  | cat _ _ h g =>
    rw [expr,FragCheck.Pattern.expr,h,g]

theorem run_eq {m : World} (g : Syntax m) (w : m.R.Word) (ρ : Nat → m.R.Word) (q : Query) :
    run g w ρ q ↔ FragCheck.Pattern.run hasWords g w ρ q := by
  induction q generalizing ρ with
  | bind k q ih =>
    exact exists_congr fun x =>
      and_congr Iff.rfl (and_congr Iff.rfl (ih (extend ρ x)))
  | either _ _ h j => exact or_congr (h ρ) (j ρ)
  | both _ _ h j => exact and_congr (h ρ) (j ρ)
  | matchWord e => rw [run,FragCheck.Pattern.run,expr_eq]
  | basic | different => exact Iff.rfl

theorem labels_eq (G : Exam) (m : World) : labels G m = (G m).labels hasWords := by
  have e : (fun w => run (G m) w (fun _ => m.R.word []) ModelSchema.axioms) =
      (G m).ax hasWords := funext fun w => propext (run_eq (G m) w _ _)
  rw [labels,e]
  rfl

end Matcher

namespace Syntax

theorem closed (m : World) : Closed hasWords (exam m) := by
  refine ⟨correct m,?_,?_,?_,?_,?_⟩
  · exact fun h => Grammar.tallies.form_neg h
  · exact fun h g => Grammar.tallies.form_imp h g
  · exact fun h g => Grammar.tallies.form_iff_tag h g
  · exact fun h g => Grammar.tallies.form_all h g
  · intro x y a hx hy ha
    rw [Printed.bdW,FragWord.Word.cat_assoc]
    exact Grammar.tallies.form_bd hx hy ha

abbrev labels := Matcher.labels exam

variable {P : Type} {m : World} {A : Form P} {f : P → m.R.Word}

abbrev printed (f : P → m.R.Word) (A : Form P) : m.R.Word :=
  Model.print hasWords (m := m.target) f A

def Fits (A : Form P) : Prop :=
  ∃ k : Nat, ∀ (m : World) (u : m.D) (f : P → m.R.Word), m.M.le (m.R.emb 16) u →
    (∀ i, (exam m).form (f i)) → (∀ i, m.stream.clean (f i)) →
    (∀ i, m.M.le (f i).scale u) →
    ∃ p, m.M.le p.scale (power m.R u k) ∧ m.stream.accept (labels m) p (printed f A)

theorem ofFits (h : Stable.Fits hasWords A) : Fits A := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,?_⟩
  intro m u f hu hf hc hs
  rw [labels,Matcher.labels_eq]
  exact h m.target _ (closed m) u f hu hf hc hs

theorem fits (h : Stable T0.allowed T0.axioms A) : Fits A :=
  ofFits (h.fits hasWords)

theorem template (h : FragCalc.Provable T0.allowed T0.axioms A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Fits (A.subst (SIT.pass W v)) := by
  obtain ⟨names,g⟩ := Stable.template hasWords h v
  exact ⟨names,fun W hw => ofFits (g W hw)⟩

end Syntax
end
end SIT.Sharp
