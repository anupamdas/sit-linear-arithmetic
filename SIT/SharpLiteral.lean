import SIT.SharpEmit
import SIT.SharpWordDef
import SIT.FragModalScript

/-!
# Fixed lists of literal proof lines in all zero-level models

For a fixed derivation choose the list of line templates before choosing
any model or any word argument. The printer for this list has sharply
definable length and bits. The previous proof need only provide the
antecedents. The final word is always an accepted proof of the requested
conclusion.
-/

namespace SIT.Sharp.Literal
open FragModal FragModal.Model FragCheck.Pattern FragCheck.Pattern.Printed
open FragCalc FragCalc.Stable Words Semantics
noncomputable section
variable {T : Theory} {m : Model T} (hp : T.HasWords) {P : Type} {A B : Form P}

def literalRows (f : P → m.R.Word) : List (Form P) → m.R.Word
  | [] => (m.wordStream hp).empty
  | a :: as => (m.wordStream hp).cat ((m.wordStream hp).cat (print hp f a) (m.wordStream hp).sep) (literalRows f as)

theorem literalRows_append (f : P → m.R.Word) (as bs : List (Form P)) :
    literalRows hp f (as ++ bs) = (m.wordStream hp).cat (literalRows hp f as) (literalRows hp f bs) := by
  induction as with
  | nil => exact ((m.wordStream hp).leftId _).symm
  | cons a as ih =>
    rw [List.cons_append,literalRows,ih,literalRows,(m.wordStream hp).assoc _ (literalRows hp f as)]

theorem literalRows_snoc (f : P → m.R.Word) (as : List (Form P)) (A : Form P) :
    literalRows hp f (as ++ [A]) = (m.wordStream hp).push (literalRows hp f as) (print hp f A) := by
  rw [literalRows_append,literalRows,literalRows,(m.wordStream hp).rightId,Lines.Stream.push,(m.wordStream hp).assoc]

theorem literalRows_bound {u : m.D} {f : P → m.R.Word}
    (hu : m.M.le (m.R.emb 16) u) (hf : ∀ i, m.M.le (f i).scale u)
    (as : List (Form P)) :
    m.M.le (literalRows hp f as).scale (power m.R u (cost as)) := by
  induction as with
  | nil => exact m.R.refl _
  | cons a as ih =>
    rw [cost,power_add,power_add]
    exact m.R.mul_le_mul (m.R.mul_le_mul (print_bound hp hu hf a) (tag_bound hu .sep)) ih
def FixedList (A : Form P) :=
  ∃ as : List (Form P), ∀ (m : Model T) (g : Syntax m), Closed hp g →
    ∀ (f : P → m.R.Word), (∀ i, g.form (f i)) → (∀ i, (m.wordStream hp).clean (f i)) →
      (m.wordStream hp).accept (g.labels hp) (literalRows hp f as) (print hp f A)

variable {hp}

theorem FixedList.leaf (h : ∀ (m : Model T) (g : Syntax m), Closed hp g →
    ∀ (f : P → m.R.Word), (∀ i, g.form (f i)) → g.ax hp (print hp f A)) : FixedList hp A := by
  refine ⟨[A],?_⟩
  intro m g c f hf hc
  rw [literalRows,literalRows,(m.wordStream hp).rightId]
  exact (m.wordStream hp).accept_ax (g.labels hp) (c.print_form hf A) (print_clean hc A) (h m g c f hf)

theorem FixedList.mp (h : FixedList hp (A.imp B)) (g : FixedList hp A) : FixedList hp B := by
  obtain ⟨as,h⟩ := h
  obtain ⟨bs,g⟩ := g
  refine ⟨as ++ bs ++ [B],?_⟩
  intro m r c f hf hc
  rw [literalRows_snoc,literalRows_append]
  exact (m.wordStream hp).accept_mp (r.labels hp) (h m r c f hf hc) (g m r c f hf hc)
    (c.print_form hf B) (print_clean hc B)

theorem FixedList.gen (x : Nat) (h : FixedList hp A) : FixedList hp (.all x A) := by
  obtain ⟨as,h⟩ := h
  refine ⟨as ++ [.all x A],?_⟩
  intro m g c f hf hc
  rw [literalRows_snoc]
  exact (m.wordStream hp).accept_gen (g.labels hp) (h m g c f hf hc) (c.toCorrect.var_name x)
    (c.print_form hf (.all x A)) (print_clean hc (.all x A)) rfl

variable (hp)
theorem fixedList (h : Stable T.allowed T.axioms A) : FixedList hp A := by
  induction h with
  | mp _ _ hi ha => exact hi.mp ha
  | gen x _ ih => exact ih.gen x
  | @fixed a ha =>
    apply FixedList.leaf
    intro m g c f _
    rw [print_embed]
    exact ((c.toCorrect.labels hp).ax (m.R.word_code _)).mpr ⟨a,rfl,ha⟩
  | k a b =>
    exact FixedList.leaf fun m g r _ h => g.ax_k hp
      (r.print_form h a) (r.print_form h b)
  | s a b c =>
    exact FixedList.leaf fun m g r _ h => g.ax_s hp
      (r.print_form h a) (r.print_form h b) (r.print_form h c)
  | cl a b =>
    exact FixedList.leaf fun m g r _ h => g.ax_cl hp
      (r.print_form h a) (r.print_form h b)
  | iL a b =>
    exact FixedList.leaf fun m g r _ h => g.ax_iL hp
      (r.print_form h a) (r.print_form h b)
  | iR a b =>
    exact FixedList.leaf fun m g r _ h => g.ax_iR hp
      (r.print_form h a) (r.print_form h b)
  | iI a b =>
    exact FixedList.leaf fun m g r _ h => g.ax_iI hp
      (r.print_form h a) (r.print_form h b)
  | dist x a b =>
    exact FixedList.leaf fun m g r _ h => g.ax_dist hp
      (r.toCorrect.var_name x) (r.print_form h a) (r.print_form h b)
  | t x a =>
    exact FixedList.leaf fun m g r _ h => g.ax_t hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | four x a =>
    exact FixedList.leaf fun m g r _ h => g.ax_four hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | comm x y a =>
    exact FixedList.leaf fun m g r _ h => g.ax_comm hp
      (r.toCorrect.var_name x) (r.toCorrect.var_name y) (r.print_form h a)
  | five x a =>
    exact FixedList.leaf fun m g r _ h => g.ax_five hp
      (r.toCorrect.var_name x) (r.print_form h a)
  | ax12 x y a =>
    apply FixedList.leaf
    intro m g c f hf
    change g.ax hp (impW hp m (print hp f (.atom (.eq x y))) (impW hp m
      (allW hp m _ (print hp f a)) (allW hp m _ (impW hp m (print hp f (.atom (.eq x y))) (print hp f a)))))
    rw [print_eq]
    exact g.ax_ax12 hp (c.toCorrect.var_name x) (c.toCorrect.var_name y) (c.print_form hf a)
  | bd x y a h =>
    apply FixedList.leaf
    intro m g c f hf
    change g.ax hp (iffW hp m (FragWord.Word.cat (m.laws hp) (m.R.word [.bd])
      (FragWord.Word.cat (m.laws hp) (m.R.word (varWord x))
        (FragWord.Word.cat (m.laws hp) (m.R.word (varWord y)) (print hp f a))))
      (allW hp m (m.R.word (varWord x)) (impW hp m (print hp f (.atom (.le x y))) (print hp f a))))
    rw [print_le,← FragWord.Word.cat_assoc (m.laws hp) (m.R.word (varWord x))]
    exact g.ax_bd hp (c.toCorrect.var_name x) (c.toCorrect.var_name y)
      (c.print_form hf a) (name_ne h m)

end
end SIT.Sharp.Literal

namespace SIT.Sharp.Syntax
open FragModal FragCalc
open Patterns (chain)
noncomputable section
variable {P : Type} {m : World} {A : Form P} {ps : List (Form P)}
  {q : m.R.Word} {f : P → m.R.Word}

/-- The entire output extension is this literal evaluation, for a
single standard list chosen before all model-dependent arguments. -/
abbrev block (f : P → m.R.Word) (ds : List (Form P)) :=
  Literal.literalRows (m := m.target) hasWords f ds

theorem block_bound {u : m.D} (hu : m.M.le (m.R.emb 16) u)
    (hf : ∀ i, m.M.le (f i).scale u) (ds : List (Form P)) :
    m.M.le (block f ds).scale (power m.R u (Model.cost ds)) :=
  Literal.literalRows_bound (m := m.target) hasWords hu hf ds

theorem block_append (f : P → m.R.Word) (as bs : List (Form P)) :
    block f (as ++ bs) = block f as ⋄ block f bs :=
  Literal.literalRows_append (m := m.target) hasWords f as bs

theorem block_snoc (q : m.R.Word) (f : P → m.R.Word) (as : List (Form P)) (B : Form P) :
    q ⋄ block f (as ++ [B]) = m.stream.push (q ⋄ block f as) (printed f B) := by
  have h : block f (as ++ [B]) = m.stream.push (block f as) (printed f B) :=
    Literal.literalRows_snoc (m := m.target) hasWords f as B
  rw [h]
  change m.stream.cat q (m.stream.cat (m.stream.cat _ _) _) =
    m.stream.cat (m.stream.cat (m.stream.cat q _) _) _
  repeat rw [m.stream.assoc]

private def residual (A : Form P) : List (Form P) → List (Form P)
  | [] => []
  | _ :: ps => chain ps A :: residual A ps

private theorem peel {ds : List (Form P)}
    (h : m.stream.accept (labels m) (q ⋄ block f ds) (printed f (chain ps A)))
    (hf : ∀ i, (exam m).form (f i)) (hc : ∀ i, m.stream.clean (f i))
    (facts : ∀ B ∈ ps, m.stream.member q (printed f B)) :
    m.stream.accept (labels m) (q ⋄ block f (ds ++ residual A ps)) (printed f A) := by
  induction ps generalizing ds with
  | nil => simpa only [residual,List.append_nil] using h
  | cons B ps ih =>
    have form := (closed m).print_form (f := f) hf (chain ps A)
    have clean := Model.print_clean (m := m.target) (hp := hasWords) (f := f) hc (chain ps A)
    rw [residual,show ds ++ chain ps A :: residual A ps =
      ds ++ [chain ps A] ++ residual A ps by rw [List.append_assoc]; rfl]
    apply ih _ (fun b hb => facts b (List.mem_cons_of_mem _ hb))
    rw [block_snoc]
    exact m.stream.accept_snoc _ h.1 clean
      ⟨form,Or.inr (Or.inl ⟨_,m.stream.member_left (facts B (by simp)),m.stream.accept_member _ h⟩)⟩

def Works (ps : List (Form P)) (A : Form P) (ds : List (Form P)) :=
  ∀ (m : World) (q : m.R.Word) (f : P → m.R.Word), Good q →
    (∀ i, (exam m).form (f i)) → (∀ i, m.stream.clean (f i)) →
    (∀ B ∈ ps, m.stream.member q (printed f B)) →
      m.stream.accept (labels m) (q ⋄ block f ds) (printed f A)

theorem literal (h : Stable T0.allowed T0.axioms (chain ps A)) :
    ∃ ds, Works ps A ds := by
  obtain ⟨ds,h⟩ := Literal.fixedList hasWords h
  refine ⟨ds ++ residual A ps,?_⟩
  intro m q f hq hf hc facts
  refine peel ?_ hf hc facts
  have acc : m.stream.accept (labels m) (block f ds) (printed f (chain ps A)) := by
    rw [labels,Matcher.labels_eq]
    exact h m.target _ (closed m) f hf hc
  have g := m.stream.good_cat (m.stream.ok_mono (labels m)) hq acc.1
  obtain ⟨_,clean,r,hr,e⟩ := acc
  refine ⟨g,clean,q ⋄ r,m.stream.break_cat hq.1 hr,?_⟩
  unfold join
  rw [e]
  repeat rw [m.stream.assoc]

theorem literal_template (h : FragCalc.Provable T0.allowed T0.axioms (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      ∃ ds, Works (ps.map (·.subst (SIT.pass W v))) (A.subst (SIT.pass W v)) ds := by
  obtain ⟨names,g⟩ := stable_template h v
  refine ⟨names,?_⟩
  intro W hw
  have he : (chain ps A).subst (SIT.pass W v) =
      chain (ps.map (·.subst (SIT.pass W v))) (A.subst (SIT.pass W v)) := by
    clear h g
    induction ps with
    | nil => rfl
    | cons _ _ ih => exact congrArg (Form.imp _) ih
  exact literal (he ▸ g W hw)

end
end SIT.Sharp.Syntax

namespace SIT.Sharp.WordDef
open FragDef
variable {m : World} {Γ : Ctx m.D} {P : Type} {f : Γ.X → P → m.R.Word}

theorem printed (hf : ∀ i, WordDef m Γ (fun x => f x i)) (A : Form P) :
    WordDef m Γ (fun x => Syntax.printed (f x) A) := by
  induction A with
  | hole i _ => exact hf i
  | atom a => exact word m Γ (Words.atomWord a)
  | neg _ h => exact (word m Γ [.neg]).cat h
  | imp _ _ a b => exact (word m Γ [.imp]).cat (a.cat b)
  | iff _ _ a b => exact (word m Γ [.iff]).cat (a.cat b)
  | all i _ h => exact (word m Γ [.all]).cat ((word m Γ (Words.varWord i)).cat h)
  | bd i j _ h => exact (word m Γ [.bd]).cat ((word m Γ (Words.varWord i)).cat
      ((word m Γ (Words.varWord j)).cat h))

theorem block (hf : ∀ i, WordDef m Γ (fun x => f x i)) (ds : List (Form P)) :
    WordDef m Γ (fun x => Syntax.block (f x) ds) := by
  induction ds with
  | nil => exact empty m Γ
  | cons a ds ih => exact ((printed hf a).cat (sep m Γ)).cat ih

theorem append_block {q : WFn m.h Γ} (hq : WordDef m Γ q)
    (hf : ∀ i, WordDef m Γ (fun x => f x i)) (ds : List (Form P)) :
    WordDef m Γ (fun x => q x ⋄ Syntax.block (f x) ds) :=
  hq.cat (block hf ds)

end SIT.Sharp.WordDef
