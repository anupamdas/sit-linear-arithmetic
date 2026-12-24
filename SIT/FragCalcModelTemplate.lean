import SIT.FragCalcPrintForm

/-!
# Printing ordinary Hilbert proofs from fixed templates

The exponent is independent of the model, the recognition predicates and
the (possibly nonstandard) arguments. The proof is by external induction on
a fixed stable derivation. No recursion over a model word is needed. The
actual stream checker uses the same fragment axiom matcher as FragCheck.
-/
namespace SIT.FragCalc.Stable
open Words Semantics FragModal FragModal.Model FragCheck.Pattern
open FragCheck.Pattern.Printed
variable {T : Theory} {m : Model T} {P : Type} {f : P → m.R.Word} {u : m.D} {A B : Form P}
variable (hp : T.HasWords)

def Fits (A : Form P) :=
  ∃ k : Nat, ∀ (m : Model T) (g : Syntax m), Closed hp g →
    ∀ (u : m.D) (f : P → m.R.Word), m.M.le (m.R.emb 16) u →
    (∀ i, g.form (f i)) → (∀ i, (m.wordStream hp).clean (f i)) → (∀ i, m.M.le (f i).scale u) →
    ∃ p : m.R.Word, m.M.le p.scale (power m.R u k) ∧
      (m.wordStream hp).accept (g.labels hp) p (print hp f A)

variable {hp}

theorem Fits.leaf (h : ∀ (m : Model T) (g : Syntax m), Closed hp g →
    ∀ (f : P → m.R.Word), (∀ i, g.form (f i)) → g.ax hp (print hp f A)) : Fits hp A := by
  refine ⟨A.len + 1,fun m g c u f hu hf hc hs => ⟨_,?_,(m.wordStream hp).accept_ax (g.labels hp)
    (c.print_form hf A) (print_clean hc A) (h m g c f hf)⟩⟩
  rw [power_add]
  exact m.R.mul_le_mul (print_bound hp hu hs A) (tag_bound hu .sep)

theorem Fits.mp (h : Fits hp (A.imp B)) (g : Fits hp A) : Fits hp B := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  refine ⟨k+l+B.len+1,?_⟩
  intro m r c u f hu hf hc hs
  obtain ⟨p,hp',ep⟩ := h m r c u f hu hf hc hs
  obtain ⟨q,hq,eq⟩ := g m r c u f hu hf hc hs
  refine ⟨_,?_,(m.wordStream hp).accept_mp (r.labels hp) ep eq (c.print_form hf B) (print_clean hc B)⟩
  rw [power_add,power_add,power_add]
  exact m.R.mul_le_mul (m.R.mul_le_mul (m.R.mul_le_mul hp' hq)
    (print_bound hp hu hs B)) (tag_bound hu .sep)

theorem Fits.gen (x : Nat) (h : Fits hp A) : Fits hp (.all x A) := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+(Form.all x A).len+1,?_⟩
  intro m g c u f hu hf hc hs
  obtain ⟨p,hp',ep⟩ := h m g c u f hu hf hc hs
  refine ⟨_,?_,(m.wordStream hp).accept_gen (g.labels hp) ep (c.toCorrect.var_name x)
    (c.print_form hf (.all x A)) (print_clean hc (.all x A)) rfl⟩
  rw [power_add,power_add]
  exact m.R.mul_le_mul (m.R.mul_le_mul hp' (print_bound hp hu hs _)) (tag_bound hu .sep)

variable (hp)
theorem print_eq (f : P → m.R.Word) (x y : Nat) :
    print hp f (.atom (.eq x y)) = eqW hp m (m.R.word (varWord x)) (m.R.word (varWord y)) := by
  rw [print,atomWord,literal_cons hp,literal_append hp]; rfl

theorem print_le (f : P → m.R.Word) (x y : Nat) :
    print hp f (.atom (.le x y)) = leW hp m (m.R.word (varWord x)) (m.R.word (varWord y)) := by
  rw [print,atomWord,literal_cons hp,literal_append hp]; rfl

theorem name_ne {x y : Nat} (h : x ≠ y) (m : Model T) :
    m.R.word (varWord x) ≠ m.R.word (varWord y) := by
  intro he
  exact h ((var_prefix x y [] []).mp (by rw [m.R.word_inj he])).1

theorem fits (h : Stable T.allowed T.axioms A) : Fits hp A := by
  induction h with
  | mp _ _ hi ha => exact hi.mp ha
  | gen x _ ih => exact ih.gen x
  | @fixed a ha =>
    apply Fits.leaf
    intro m g c f _
    rw [print_embed]
    exact ((c.toCorrect.labels hp).ax (m.R.word_code _)).mpr ⟨a,rfl,ha⟩
  | k a b =>
    exact Fits.leaf fun m g r _ h => g.ax_k hp
      (r.print_form h a) (r.print_form h b)
  | s a b c =>
    exact Fits.leaf fun m g r _ h => g.ax_s hp
      (r.print_form h a) (r.print_form h b) (r.print_form h c)
  | cl a b =>
    exact Fits.leaf fun m g r _ h => g.ax_cl hp
      (r.print_form h a) (r.print_form h b)
  | iL a b =>
    exact Fits.leaf fun m g r _ h => g.ax_iL hp
      (r.print_form h a) (r.print_form h b)
  | iR a b =>
    exact Fits.leaf fun m g r _ h => g.ax_iR hp
      (r.print_form h a) (r.print_form h b)
  | iI a b =>
    exact Fits.leaf fun m g r _ h => g.ax_iI hp
      (r.print_form h a) (r.print_form h b)
  | dist x a b =>
    exact Fits.leaf fun m g r _ h => g.ax_dist hp
      (r.toCorrect.var_name x) (r.print_form h a) (r.print_form h b)
  | t x a =>
    exact Fits.leaf fun m g r _ h => g.ax_t hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | four x a =>
    exact Fits.leaf fun m g r _ h => g.ax_four hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | comm x y a =>
    exact Fits.leaf fun m g r _ h => g.ax_comm hp
      (r.toCorrect.var_name x) (r.toCorrect.var_name y) (r.print_form h a)
  | five x a =>
    exact Fits.leaf fun m g r _ h => g.ax_five hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | ax12 x y a =>
    apply Fits.leaf
    intro m g c f hf
    change g.ax hp (impW hp m (print hp f (.atom (.eq x y))) (impW hp m
      (allW hp m _ (print hp f a)) (allW hp m _ (impW hp m (print hp f (.atom (.eq x y))) (print hp f a)))))
    rw [print_eq]
    exact g.ax_ax12 hp (c.toCorrect.var_name x) (c.toCorrect.var_name y) (c.print_form hf a)
  | bd x y a h =>
    apply Fits.leaf
    intro m g c f hf
    change g.ax hp (iffW hp m (FragWord.Word.cat (m.laws hp) (m.R.word [.bd])
      (FragWord.Word.cat (m.laws hp) (m.R.word (varWord x))
        (FragWord.Word.cat (m.laws hp) (m.R.word (varWord y)) (print hp f a))))
      (allW hp m (m.R.word (varWord x)) (impW hp m (print hp f (.atom (.le x y))) (print hp f a))))
    rw [print_le,← FragWord.Word.cat_assoc (m.laws hp) (m.R.word (varWord x))]
    exact g.ax_bd hp (c.toCorrect.var_name x) (c.toCorrect.var_name y)
      (c.print_form hf a) (name_ne h m)

theorem template (h : Provable T.allowed T.axioms A) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      Fits hp (A.subst (pass W v)) := by
  obtain ⟨names,g⟩ := stable_template h v
  exact ⟨names,fun W hw => (g W hw).fits hp⟩

end SIT.FragCalc.Stable
