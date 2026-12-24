import SIT.FragCalcPrint
import SIT.FragCheckIntro

/-!
# Formation and absence of separators in printed templates

Standard agreement alone does not provide closure under the constructors.
The five introduction laws below are required on arbitrary internal words.
No arithmetic classifier is selected here. The proof of cleanliness works
entirely at the level of the printer and its actual arguments.
-/
namespace SIT.FragCheck.Pattern
open Semantics FragModal Words Printed

variable {T : Theory} {m : Model T} {P : Type} {f : P → m.R.Word} (hp : T.HasWords)

structure Closed (g : Syntax m) : Prop extends Correct g where
  form_neg : ∀ {a}, g.form a → g.form (negW hp m a)
  form_imp : ∀ {a b}, g.form a → g.form b → g.form (impW hp m a b)
  form_iff : ∀ {a b}, g.form a → g.form b → g.form (iffW hp m a b)
  form_all : ∀ {x a}, g.name x → g.form a → g.form (allW hp m x a)
  form_bd : ∀ {x y a}, g.name x → g.name y → g.form a → g.form (bdW hp m x y a)

variable {hp} {g : Syntax m} (c : Closed hp g)

theorem Correct.var_name (h : Correct g) (x : Nat) : g.name (m.R.word (varWord x)) :=
  (h.name (m.R.word_code _)).mpr ((StringArithmetic.isVar_iff _).mpr ⟨x, rfl⟩)

theorem Correct.form_atom (h : Correct g) (a : Atom) : g.form (m.R.word (atomWord a)) :=
  (h.form (m.R.word_code _)).mpr ⟨.atom a, rfl⟩

include c in
theorem Closed.print_form (hf : ∀ i, g.form (f i)) (A : Form P) :
    g.form (Model.print hp f A) := by
  induction A with
  | hole i => exact hf i
  | atom a => exact c.toCorrect.form_atom a
  | neg _ ih => exact c.form_neg ih
  | imp _ _ ih ij => exact c.form_imp ih ij
  | iff _ _ ih ij => exact c.form_iff ih ij
  | all x _ ih => exact c.form_all (c.toCorrect.var_name x) ih
  | bd x y a ih =>
    have h := c.form_bd (c.toCorrect.var_name x) (c.toCorrect.var_name y) ih
    rw [bdW, FragWord.Word.cat_assoc] at h
    exact h

end SIT.FragCheck.Pattern

namespace SIT.FragModal.Model
open Words

variable {T : Theory} {m : Model T} {P : Type} {f : P → m.R.Word} {hp : T.HasWords}

theorem print_clean (hf : ∀ i, (m.wordStream hp).clean (f i)) (A : Form P) :
    (m.wordStream hp).clean (print hp f A) := by
  have tag : ∀ d : Tok, d ≠ .sep → (m.wordStream hp).clean (m.R.word [d]) :=
    fun _ => FragWord.token_clean m.R (m.laws hp)
  have name : ∀ x : Nat, (m.wordStream hp).clean (m.R.word (varWord x)) := by
    intro x
    apply FragWord.clean_of_no_sep
    induction x <;> simp_all [varWord]
  induction A with
  | hole i => exact hf i
  | atom a => exact FragWord.word_clean m.R (m.laws hp) (.atom a)
  | neg _ ih => exact (m.wordStream hp).clean_cat (tag .neg (by decide)) ih
  | imp _ _ ih ij =>
    exact (m.wordStream hp).clean_cat (tag .imp (by decide)) ((m.wordStream hp).clean_cat ih ij)
  | iff _ _ ih ij =>
    exact (m.wordStream hp).clean_cat (tag .iff (by decide)) ((m.wordStream hp).clean_cat ih ij)
  | all x _ ih =>
    exact (m.wordStream hp).clean_cat (tag .all (by decide)) ((m.wordStream hp).clean_cat (name x) ih)
  | bd x y _ ih =>
    exact (m.wordStream hp).clean_cat (tag .bd (by decide)) ((m.wordStream hp).clean_cat (name x)
      ((m.wordStream hp).clean_cat (name y) ih))

end SIT.FragModal.Model
