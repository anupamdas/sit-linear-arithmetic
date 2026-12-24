import SIT.FragModalPrint
import SIT.FragCalcModelTemplate

/-!
# Term-valued printing of fixed Hilbert derivations

A single list of template lines is chosen before the model and the
arguments. Its literal concatenation has term-valued scale and payload.
This strengthens existence of a short proof to an explicit compiler for
each stable template. It recurses only on ordinary standard lists of
template lines and never on the proof being replayed.
-/
namespace SIT.FragModal.Model
open Semantics
variable {T : Theory} {m : Model T} (hp : T.Positive) {P : Type}

def rows (f : P → m.R.Word) : List (Form P) → m.R.Word
  | [] => (m.stream hp).empty
  | a :: as => (m.stream hp).cat ((m.stream hp).cat (print hp f a) (m.stream hp).sep) (rows f as)

def cost : List (Form P) → Nat
  | [] => 0
  | a :: as => a.len + 1 + cost as

theorem rows_append (f : P → m.R.Word) (as bs : List (Form P)) :
    rows hp f (as ++ bs) = (m.stream hp).cat (rows hp f as) (rows hp f bs) := by
  induction as with
  | nil => exact ((m.stream hp).leftId _).symm
  | cons a as ih =>
    rw [List.cons_append,rows,ih,rows,(m.stream hp).assoc _ (rows hp f as)]

theorem rows_snoc (f : P → m.R.Word) (as : List (Form P)) (A : Form P) :
    rows hp f (as ++ [A]) = (m.stream hp).push (rows hp f as) (print hp f A) := by
  rw [rows_append,rows,rows,(m.stream hp).rightId,Lines.Stream.push,(m.stream hp).assoc]

theorem rows_bound {u : m.D} {f : P → m.R.Word}
    (hu : m.M.le (m.R.emb 16) u) (hf : ∀ i, m.M.le (f i).scale u)
    (as : List (Form P)) :
    m.M.le (rows hp f as).scale (power m.R u (cost as)) := by
  induction as with
  | nil => exact m.R.refl _
  | cons a as ih =>
    rw [cost,power_add,power_add]
    exact m.R.mul_le_mul (m.R.mul_le_mul (print_bound hp hu hf a) (tag_bound hu .sep)) ih
end SIT.FragModal.Model

namespace SIT.FragDef
open FragBuss FragModal
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i}
    {Γ : Ctx D} {P : Type} {f : Γ.X → P → H.ring.Word}

theorem WNum.rows (hi : 1 ≤ i)
    (hf : ∀ a, WNum H Γ (fun x => f x a)) (as : List (Form P)) :
    WNum H Γ (fun x => Model.rows (m := H.toGraphModel) (positive hi) (f x) as) := by
  induction as with
  | nil => exact .empty H Γ
  | cons a as ih => exact ((WNum.print hi hf a).cat (WNum.sep H Γ) hi).cat ih hi
end SIT.FragDef

namespace SIT.FragCalc.Stable
open Words Semantics FragModal FragModal.Model FragCheck.Pattern
open FragCheck.Pattern.Printed
variable {T : Theory} {m : Model T} {P : Type} {A B : Form P}
variable (hp : T.Positive)

def Script (A : Form P) :=
  ∃ as : List (Form P), ∀ (m : Model T) (g : Syntax m), Closed hp g →
    ∀ (f : P → m.R.Word), (∀ i, g.form (f i)) → (∀ i, (m.stream hp).clean (f i)) →
      (m.stream hp).accept (g.labels hp) (rows hp f as) (print hp f A)

variable {hp}

theorem Script.fits (h : Script hp A) : Fits hp.hasWords A := by
  obtain ⟨as,h⟩ := h
  exact ⟨Model.cost as,fun m g c _ f hu hf hc hs =>
    ⟨_,rows_bound hp hu hs as,h m g c f hf hc⟩⟩

theorem Script.leaf (h : ∀ (m : Model T) (g : Syntax m), Closed hp g →
    ∀ (f : P → m.R.Word), (∀ i, g.form (f i)) → g.ax hp (print hp f A)) : Script hp A := by
  refine ⟨[A],?_⟩
  intro m g c f hf hc
  rw [rows,rows,(m.stream hp).rightId]
  exact (m.stream hp).accept_ax (g.labels hp) (c.print_form hf A) (print_clean hc A) (h m g c f hf)

theorem Script.mp (h : Script hp (A.imp B)) (g : Script hp A) : Script hp B := by
  obtain ⟨as,h⟩ := h
  obtain ⟨bs,g⟩ := g
  refine ⟨as ++ bs ++ [B],?_⟩
  intro m r c f hf hc
  rw [rows_snoc,rows_append]
  exact (m.stream hp).accept_mp (r.labels hp) (h m r c f hf hc) (g m r c f hf hc)
    (c.print_form hf B) (print_clean hc B)

theorem Script.gen (x : Nat) (h : Script hp A) : Script hp (.all x A) := by
  obtain ⟨as,h⟩ := h
  refine ⟨as ++ [.all x A],?_⟩
  intro m g c f hf hc
  rw [rows_snoc]
  exact (m.stream hp).accept_gen (g.labels hp) (h m g c f hf hc) (c.toCorrect.var_name x)
    (c.print_form hf (.all x A)) (print_clean hc (.all x A)) rfl

variable (hp)
theorem script (h : Stable T.allowed T.axioms A) : Script hp A := by
  induction h with
  | mp _ _ hi ha => exact hi.mp ha
  | gen x _ ih => exact ih.gen x
  | @fixed a ha =>
    apply Script.leaf
    intro m g c f _
    rw [print_embed]
    exact ((c.toCorrect.labels hp).ax (m.R.word_code _)).mpr ⟨a,rfl,ha⟩
  | k a b =>
    exact Script.leaf fun m g r _ h => g.ax_k hp
      (r.print_form h a) (r.print_form h b)
  | s a b c =>
    exact Script.leaf fun m g r _ h => g.ax_s hp
      (r.print_form h a) (r.print_form h b) (r.print_form h c)
  | cl a b =>
    exact Script.leaf fun m g r _ h => g.ax_cl hp
      (r.print_form h a) (r.print_form h b)
  | iL a b =>
    exact Script.leaf fun m g r _ h => g.ax_iL hp
      (r.print_form h a) (r.print_form h b)
  | iR a b =>
    exact Script.leaf fun m g r _ h => g.ax_iR hp
      (r.print_form h a) (r.print_form h b)
  | iI a b =>
    exact Script.leaf fun m g r _ h => g.ax_iI hp
      (r.print_form h a) (r.print_form h b)
  | dist x a b =>
    exact Script.leaf fun m g r _ h => g.ax_dist hp
      (r.toCorrect.var_name x) (r.print_form h a) (r.print_form h b)
  | t x a =>
    exact Script.leaf fun m g r _ h => g.ax_t hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | four x a =>
    exact Script.leaf fun m g r _ h => g.ax_four hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | comm x y a =>
    exact Script.leaf fun m g r _ h => g.ax_comm hp
      (r.toCorrect.var_name x) (r.toCorrect.var_name y) (r.print_form h a)
  | five x a =>
    exact Script.leaf fun m g r _ h => g.ax_five hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | ax12 x y a =>
    apply Script.leaf
    intro m g c f hf
    change g.ax hp (impW hp m (print hp f (.atom (.eq x y))) (impW hp m
      (allW hp m _ (print hp f a)) (allW hp m _ (impW hp m (print hp f (.atom (.eq x y))) (print hp f a)))))
    rw [print_eq]
    exact g.ax_ax12 hp (c.toCorrect.var_name x) (c.toCorrect.var_name y) (c.print_form hf a)
  | bd x y a h =>
    apply Script.leaf
    intro m g c f hf
    change g.ax hp (iffW hp m (FragWord.Word.cat (m.weak hp) (m.R.word [.bd])
      (FragWord.Word.cat (m.weak hp) (m.R.word (varWord x))
        (FragWord.Word.cat (m.weak hp) (m.R.word (varWord y)) (print hp f a))))
      (allW hp m (m.R.word (varWord x)) (impW hp m (print hp f (.atom (.le x y))) (print hp f a))))
    rw [print_le,← FragWord.Word.cat_assoc (m.weak hp) (m.R.word (varWord x))]
    exact g.ax_bd hp (c.toCorrect.var_name x) (c.toCorrect.var_name y)
      (c.print_form hf a) (name_ne h m)

theorem script_template (h : Provable T.allowed T.axioms A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Script hp (A.subst (pass W v)) := by
  obtain ⟨names,g⟩ := stable_template h v
  exact ⟨names,fun W hw => (g W hw).script hp⟩

end SIT.FragCalc.Stable
