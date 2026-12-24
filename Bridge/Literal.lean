import Bridge.Branches
import Bridge.View
import SIT.SharpLiteral

/-!
# Fixed proofs in the polynomial-induction calculus

The arithmetic part of an auxiliary proof uses a finite list of ordinary
polynomial-induction axioms. Each fixed line is checked at its literal code.
The logical leaves of stable derivations use the matrix-free matcher.
-/
namespace SIT.Sharp.Recast
open FragModal FragModal.Model FragCalc FragCalc.Stable Words Semantics
open FragCheck.Pattern.Printed
open Syntax (exam printed block closed block_snoc)
open Patterns (chain)
noncomputable section
variable {P : Type} {A B : Form P} {m : World} {ps : List (Form P)}
  {q : m.R.Word} {f : P → m.R.Word}

def FixedList (A : Form P) :=
  ∃ as : List (Form P), ∀ (m : World) (f : P → m.R.Word),
    (∀ i, (exam m).form (f i)) → (∀ i, m.stream.clean (f i)) →
      m.stream.accept (labels m) (block f as) (printed f A)

theorem FixedList.leaf (h : ∀ (m : World)
    (f : P → m.R.Word), (∀ i, (exam m).form (f i)) → (labels m).ax (printed f A)) :
    FixedList A := by
  refine ⟨[A],?_⟩
  intro m f hf hc
  change m.stream.accept _ (m.stream.cat _ m.stream.empty) _
  rw [m.stream.rightId]
  exact m.stream.accept_ax (labels m)
    ((closed m).print_form hf A) (print_clean (hp := hasWords) (m := m.target) hc A) (h m f hf)

theorem FixedList.mp (h : FixedList (A.imp B)) (g : FixedList A) : FixedList B := by
  obtain ⟨as,h⟩ := h
  obtain ⟨bs,g⟩ := g
  refine ⟨as ++ bs ++ [B],?_⟩
  intro m f hf hc
  rw [Syntax.block,Literal.literalRows_snoc,Literal.literalRows_append]
  exact m.stream.accept_mp (labels m) (h m f hf hc) (g m f hf hc)
    ((closed m).print_form hf B) (print_clean (hp := hasWords) (m := m.target) hc B)

theorem FixedList.gen (x : Nat) (h : FixedList A) : FixedList (.all x A) := by
  obtain ⟨as,h⟩ := h
  refine ⟨as ++ [.all x A],?_⟩
  intro m f hf hc
  rw [Syntax.block,Literal.literalRows_snoc]
  exact m.stream.accept_gen (labels m) (h m f hf hc) ((closed m).toCorrect.var_name x)
    ((closed m).print_form hf (.all x A)) (print_clean (hp := hasWords) (m := m.target) hc (.all x A)) rfl

theorem fixedList (u : UniformProof A) : FixedList A := by
  obtain ⟨l,e,h⟩ := u
  induction h with
  | mp _ _ hi ha => exact hi.mp ha
  | gen x _ ih => exact ih.gen x
  | @fixed a ha =>
    apply FixedList.leaf
    intro m f _
    rw [printed,print_embed]
    exact fixed (e.ax ha)
  | k a b =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_k hasWords
      ((closed m).print_form h a) ((closed m).print_form h b)
  | s a b c =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_s hasWords
      ((closed m).print_form h a) ((closed m).print_form h b) ((closed m).print_form h c)
  | cl a b =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_cl hasWords
      ((closed m).print_form h a) ((closed m).print_form h b)
  | iL a b =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_iL hasWords
      ((closed m).print_form h a) ((closed m).print_form h b)
  | iR a b =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_iR hasWords
      ((closed m).print_form h a) ((closed m).print_form h b)
  | iI a b =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_iI hasWords
      ((closed m).print_form h a) ((closed m).print_form h b)
  | dist x a b =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_dist hasWords
      ((closed m).toCorrect.var_name x) ((closed m).print_form h a) ((closed m).print_form h b)
  | t x a =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_t hasWords
      ((closed m).toCorrect.var_name x) ((closed m).print_form h a)
  | four x a =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_four hasWords
      ((closed m).toCorrect.var_name x) ((closed m).print_form h a)
  | comm x y a =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_comm hasWords
      ((closed m).toCorrect.var_name x) ((closed m).toCorrect.var_name y) ((closed m).print_form h a)
  | five x a =>
    exact FixedList.leaf fun m _ h => logical <| (logic m).ax_five hasWords
      ((closed m).toCorrect.var_name x) ((closed m).print_form h a)
  | ax12 x y a =>
    apply FixedList.leaf
    intro m f hf
    apply logical
    change (logic m).ax hasWords (impW hasWords m.target (print hasWords (m := m.target) f (.atom (.eq x y))) (impW hasWords m.target
      (allW hasWords m.target _ (print hasWords (m := m.target) f a)) (allW hasWords m.target _ (impW hasWords m.target (print hasWords (m := m.target) f (.atom (.eq x y))) (print hasWords (m := m.target) f a)))))
    rw [print_eq]
    exact (logic m).ax_ax12 hasWords ((closed m).toCorrect.var_name x) ((closed m).toCorrect.var_name y) ((closed m).print_form hf a)
  | bd x y a h =>
    apply FixedList.leaf
    intro m f hf
    apply logical
    change (logic m).ax hasWords (iffW hasWords m.target (FragWord.Word.cat (m.target.laws hasWords) (m.R.word [.bd])
      (FragWord.Word.cat (m.target.laws hasWords) (m.R.word (varWord x))
        (FragWord.Word.cat (m.target.laws hasWords) (m.R.word (varWord y)) (print hasWords (m := m.target) f a))))
      (allW hasWords m.target (m.R.word (varWord x)) (impW hasWords m.target (print hasWords (m := m.target) f (.atom (.le x y))) (print hasWords (m := m.target) f a))))
    rw [print_le,← FragWord.Word.cat_assoc (m.target.laws hasWords) (m.R.word (varWord x))]
    exact (logic m).ax_bd hasWords ((closed m).toCorrect.var_name x) ((closed m).toCorrect.var_name y)
      ((closed m).print_form hf a) (name_ne h m.target)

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

theorem literal (h : UniformProof (chain ps A)) :
    ∃ ds, Works ps A ds := by
  obtain ⟨ds,h⟩ := fixedList h
  refine ⟨ds ++ residual A ps,?_⟩
  intro m q f hq hf hc facts
  refine peel ?_ hf hc facts
  have acc : m.stream.accept (labels m) (block f ds) (printed f (chain ps A)) := by
    exact h m f hf hc
  have g := m.stream.good_cat (m.stream.ok_mono (labels m)) hq acc.1
  obtain ⟨_,clean,r,hr,e⟩ := acc
  refine ⟨g,clean,q ⋄ r,m.stream.break_cat hq.1 hr,?_⟩
  unfold join
  rw [e]
  repeat rw [m.stream.assoc]

theorem literal_template (h : Derive (chain ps A)) (v : Nat) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ v → x ∈ W) →
      ∃ ds, Works (ps.map (·.subst (SIT.pass W v))) (A.subst (SIT.pass W v)) ds := by
  obtain ⟨names,g⟩ := h.template v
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
end SIT.Sharp.Recast
