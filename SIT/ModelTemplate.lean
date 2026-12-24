import SIT.ModelPrint
import SIT.OrdinaryLaws

/-! Fixed proof templates with arbitrary internal formula words as parameters.
The polynomial exponent is chosen before the model or any arguments. -/
namespace SIT.Stable
open Scan Words Semantics.RingOps OrdinaryH
open Scan.Grammar (counts)
open Param (Model)
open ModelSchema.Printed
open Arithmetic (base)

variable {m : Model} {P : Type} {f : P → m.R.Word} {u : m.D} {A B : Form P}

def Fits (A : Form P) :=
  ∃ k : Nat, ∀ (m : Model) (u : m.D) (f : P → m.R.Word), m.M.le (m.R.emb 16) u →
    (∀ i, counts.form m (f i)) → (∀ i, m.M.le (f i).scale u) →
    ∃ p : m.R.Word, m.M.le p.scale (power m u k) ∧
      (m.R.stream m.ind).accept (labels m) p (print f A)

theorem Fits.leaf (h : ∀ (m : Model) (f : P → m.R.Word), (∀ i, counts.form m (f i)) →
    (tests m).ax (print f A)) : Fits A := by
  refine ⟨A.len + 1,fun m u f hu hf hs => ⟨_,?_,(m.R.stream m.ind).accept_ax (labels m)
    (form hf A) (print_clean hf A) (h m f hf)⟩⟩
  rw [power_add]
  exact m.R.mul_le_mul (print_bound hu hs A) (tag_bound hu .sep)

theorem Fits.mp (h : Fits (A.imp B)) (g : Fits A) : Fits B := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  refine ⟨k+l+B.len+1,?_⟩
  intro m u f hu hf hs
  obtain ⟨p,hp,ep⟩ := h m u f hu hf hs
  obtain ⟨q,hq,eq⟩ := g m u f hu hf hs
  refine ⟨_,?_,(m.R.stream m.ind).accept_mp (labels m) ep eq (form hf B) (print_clean hf B)⟩
  rw [power_add,power_add,power_add]
  exact m.R.mul_le_mul (m.R.mul_le_mul (m.R.mul_le_mul hp hq)
    (print_bound hu hs B)) (tag_bound hu .sep)

theorem Fits.gen (x : Nat) (h : Fits A) : Fits (.all x A) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+(Form.all x A).len+1,?_⟩
  intro m u f hu hf hs
  obtain ⟨p,hp,ep⟩ := h m u f hu hf hs
  refine ⟨_,?_,(m.R.stream m.ind).accept_gen (labels m) ep (Word.var_name m.ind m.R x)
    (form hf (.all x A)) (print_clean hf (.all x A)) rfl⟩
  rw [power_add,power_add]
  exact m.R.mul_le_mul (m.R.mul_le_mul hp (print_bound hu hs _)) (tag_bound hu .sep)

theorem print_eq (f : P → m.R.Word) (x y : Nat) :
    print f (.atom (.eq x y)) = eqW m (m.R.word (varWord x)) (m.R.word (varWord y)) := by
  rw [print,atomWord,literal_cons,literal_append]; rfl

theorem print_le (f : P → m.R.Word) (x y : Nat) :
    print f (.atom (.le x y)) = leW m (m.R.word (varWord x)) (m.R.word (varWord y)) := by
  rw [print,atomWord,literal_cons,literal_append]; rfl

theorem name_ne {x y : Nat} (h : x ≠ y) (m : Model) :
    m.R.word (varWord x) ≠ m.R.word (varWord y) := by
  intro he
  exact h ((var_prefix x y [] []).mp (by rw [m.R.word_inj he])).1

theorem fits (h : Stable base A) : Fits A := by
  induction h with
  | mp _ _ hi ha => exact hi.mp ha
  | gen x _ ih => exact ih.gen x
  | @fixed a ha =>
    apply Fits.leaf
    intro m f _
    rw [print_embed]
    exact ((anchors m).ax (m.R.word_code _)).mpr ⟨a,rfl,ha⟩
  | k a b =>
    exact Fits.leaf fun m _ h => (tests m).ax_k
      (form h a) (form h b)
  | s a b c =>
    exact Fits.leaf fun m _ h => (tests m).ax_s
      (form h a) (form h b) (form h c)
  | cl a b =>
    exact Fits.leaf fun m _ h => (tests m).ax_cl
      (form h a) (form h b)
  | iL a b =>
    exact Fits.leaf fun m _ h => (tests m).ax_iL
      (form h a) (form h b)
  | iR a b =>
    exact Fits.leaf fun m _ h => (tests m).ax_iR
      (form h a) (form h b)
  | iI a b =>
    exact Fits.leaf fun m _ h => (tests m).ax_iI
      (form h a) (form h b)
  | dist x a b =>
    exact Fits.leaf fun m _ h => (tests m).ax_dist
      (Word.var_name m.ind m.R x) (form h a) (form h b)
  | t x a =>
    exact Fits.leaf fun m _ h => (tests m).ax_t
      (Word.var_name m.ind m.R x) (form h a)
  | four x a =>
    exact Fits.leaf fun m _ h => (tests m).ax_four
      (Word.var_name m.ind m.R x) (form h a)
  | comm x y a =>
    exact Fits.leaf fun m _ h => (tests m).ax_comm
      (Word.var_name m.ind m.R x) (Word.var_name m.ind m.R y) (form h a)
  | five x a =>
    exact Fits.leaf fun m _ h => (tests m).ax_five
      (Word.var_name m.ind m.R x) (form h a)
  | ax12 x y a =>
    apply Fits.leaf
    intro m f hf
    change (tests m).ax (impW m (print f (.atom (.eq x y))) (impW m
      (allW m _ (print f a)) (allW m _ (impW m (print f (.atom (.eq x y))) (print f a)))))
    rw [print_eq]
    exact (tests m).ax_ax12 (Word.var_name m.ind m.R x) (Word.var_name m.ind m.R y) (form hf a)
  | bd x y a h =>
    apply Fits.leaf
    intro m f hf
    change (tests m).ax (iffW m (m.R.word [.bd] ⋄ m.R.word (varWord x) ⋄
        m.R.word (varWord y) ⋄ print f a)
      (allW m (m.R.word (varWord x)) (impW m (print f (.atom (.le x y))) (print f a))))
    rw [print_le,← assoc (m.R.word (varWord x))]
    exact (tests m).ax_bd (Word.var_name m.ind m.R x) (Word.var_name m.ind m.R y)
      (form hf a) (name_ne h m)

theorem template (h : Provable base A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Fits (A.subst (pass W v)) := by
  obtain ⟨names,g⟩ := stable_template h v
  exact ⟨names,fun W hw => (g W hw).fits⟩

end SIT.Stable
