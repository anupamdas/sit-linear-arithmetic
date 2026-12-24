import Bridge.AxiomLeaf

/-!
# Discharging leaf obligations

Name certificates and distinctions are read from an earlier proof
prefix. A literal name in the induction pattern gets its own fixed
proof. Arbitrary formula and matrix holes use the previously established
certificates at the same table key.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open Grammar Words Build Syntax
open Recast.Names (Valid wrappedWord certificate separated)
open QNames (headers literalStatement)
open FragModal.Model (print print_embed)
noncomputable section
variable {m : World} {p q v : m.R.Word} {k : Nat} {W : List Nat}
    {u : Data p k W} {ρ f : Env m} {a b c : Term} {z : Term → Bool}

structure Certified (u : Data p k W) (q : m.R.Word) : Prop where
  form : ∀ {x y}, Mark.retained FragLengthGraph.lengthF p k x → u.get x y → m.stream.member q (Node.line Node.isForm.body y)
  matrix : ∀ {x y}, Mark.retained FragLengthGraph.lengthF p k x → u.get x y → (exam m).matrix x →
    m.stream.member q (Node.line Node.isMatrix.body y)

theorem Certified.append (h : Certified u q) : Certified u (q ⋄ v) :=
  ⟨fun v g => m.stream.member_left (h.form v g),fun v g e => m.stream.member_left (h.matrix v g e)⟩

def Named (W : List Nat) (z : Term → Bool) (f : Env m) (q : m.R.Word) (i : Term) :=
  i.flag = false → m.stream.member q (certificate (z i) (wrappedWord W (f i)))

def Apart (W : List Nat) (f : Env m) (q : m.R.Word) (t : Nat × Nat) :=
  m.stream.member q (separated (wrappedWord W (f (.name t.1))) (wrappedWord W (f (.name t.2))))

namespace Term

def leaf : Term → List F
  | .one .. | .two .. | .three .. => []
  | t => t.ps

omit [View] in
theorem checks_sub {r i : Term} (hr : r.checks ρ) (hi : i ∈ r.subs) : i.checks ρ := by
  induction r with
  | name | lit | arg | matrix => cases List.mem_singleton.mp hi; exact hr
  | one _ _ ih =>
    rw [subs,List.mem_cons] at hi
    rcases hi with rfl|hi
    · exact hr
    exact ih hr hi
  | two _ _ _ ih jh =>
    rw [subs,List.mem_cons,List.mem_append] at hi
    rcases hi with rfl|hi|hi
    · exact hr
    · exact ih hr.1 hi
    exact jh hr.2 hi
  | three _ _ _ _ ih jh kh =>
    simp only [subs,List.mem_cons,List.mem_append] at hi
    rcases hi with rfl|(hi|hi)|hi
    · exact hr
    · exact ih hr.1 hi
    · exact jh hr.2.1 hi
    exact kh hr.2.2 hi

theorem leaf_in {r : Term} {A : F} (h : A ∈ r.leaves) : ∃ i ∈ r.subs, A ∈ i.leaf := by
  induction r with
  | name | lit | arg | matrix => exact ⟨_,List.mem_singleton_self _,h⟩
  | one _ _ ih =>
    obtain ⟨i,hi,g⟩ := ih h
    exact ⟨i,List.mem_cons_of_mem _ hi,g⟩
  | two _ _ _ ih jh =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,hi,g⟩ := ih h
      exact ⟨i,List.mem_cons_of_mem _ (List.mem_append_left _ hi),g⟩
    obtain ⟨i,hi,g⟩ := jh h
    exact ⟨i,List.mem_cons_of_mem _ (List.mem_append_right _ hi),g⟩
  | three _ _ _ _ ih jh kh =>
    simp only [leaves,List.mem_append] at h
    rcases h with (h|h)|h
    · obtain ⟨i,hi,g⟩ := ih h
      exact ⟨i,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hi)),g⟩
    · obtain ⟨i,hi,g⟩ := jh h
      exact ⟨i,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hi)),g⟩
    obtain ⟨i,hi,g⟩ := kh h
    exact ⟨i,List.mem_cons_of_mem _ (List.mem_append_right _ hi),g⟩

private theorem literal_print {j : Nat} (h : Known u ρ f (.lit j)) :
    printed f ((literal j).subst (SIT.pass W 0)) =
      m.R.word (word (literalStatement W j)) := by
  have e : u.name (m.R.word (varWord j)) (m.R.word (headers W) ⋄ f (.lit j)) := h.1.2
  have he := Recast.Names.Graph.standard u.names j e
  unfold literal printed literalStatement
  rw [Form.subst,Form.subst,Form.subst,Form.subst_embed,print,print,Node.print_pass hasWords,print_embed]
  change m.R.word [.all] ⋄ m.R.word (varWord 0) ⋄ m.R.word [.imp] ⋄
    (m.R.word (headers W) ⋄ f (.lit j)) ⋄ m.R.word _ = _
  rw [he]
  symm
  rw [word,MatrixScan.cons_eq,MatrixScan.append_eq,word,MatrixScan.cons_eq m .imp,MatrixScan.append_eq]

theorem leaf_script (hw : 0 ∉ W) (proj : Projections W) (z : Term → Bool) (r : Term) :
    ∃ ds : List F, ∀ {m : World} {p q : m.R.Word} {k : Nat} {u : Data p k W} {ρ f : Env m},
      r.checks ρ → r.Site p k ρ → (∀ i, Valid (f i)) → Known u ρ f r → Recast.Good q → Certified u q →
      Named W z f q r → Recast.Good (q ⋄ block f ds) ∧ Ready W f (q ⋄ block f ds) r.leaf := by
  cases r with
  | name j =>
    let t := Term.name j
    refine ⟨(proj.rows (z t)).map (asTerm t),?_⟩
    intro m p q k u ρ f _ _ hf _ g _ h
    rw [block_asTerm]
    have proof := proj.works (z t) m q _ g (hf t) (h rfl)
    refine ⟨proof.1,?_⟩
    intro B hb
    cases List.mem_singleton.mp hb
    rw [print_cert]
    exact m.stream.accept_member _ proof
  | arg j =>
    refine ⟨[],?_⟩
    intro m p q k u ρ f _ site _ e g ct _
    rw [show block f [] = m.stream.empty from rfl,rightId]
    refine ⟨g,?_⟩
    intro B hb
    cases List.mem_singleton.mp hb
    rw [print_cert]
    exact ct.form (site.2.1 rfl) e.1.2
  | matrix =>
    refine ⟨[],?_⟩
    intro m p q k u ρ f chk site _ e g ct _
    rw [show block f [] = m.stream.empty from rfl,rightId]
    refine ⟨g,?_⟩
    intro B hb
    cases List.mem_singleton.mp hb
    rw [print_cert]
    exact ct.matrix (site.2.1 rfl) e.1.2 chk
  | lit j =>
    obtain ⟨ds,s⟩ := Recast.Names.fixed (NameProof.literal_provable hw j)
    refine ⟨ds.map (asTerm (.lit j)),?_⟩
    intro m p q k u ρ f _ _ hf e g _ _
    rw [block_asTerm]
    have done := s m q (fun _ => f (.lit j)) g (fun _ => (hf _).1)
      (fun _ => (hf _).2) (by simp)
    refine ⟨done.1,?_⟩
    intro B hb
    cases List.mem_singleton.mp hb
    rw [literal_print e]
    exact m.stream.accept_member _ (by
      unfold printed at done
      rw [print_embed] at done
      exact done)
  | one | two | three =>
    all_goals
      refine ⟨[],?_⟩
      intro m p q k u ρ f _ _ _ _ g _ _
      rw [show block f [] = m.stream.empty from rfl,rightId]
      exact ⟨g,by simp [Ready,leaf]⟩

end Term
end
end SIT.Sharp.Recast.Axiom
