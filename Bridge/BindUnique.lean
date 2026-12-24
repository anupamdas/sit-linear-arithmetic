import Bridge.BindTree

/-! # A fixed guard has unique values at every name position -/
namespace SIT.Sharp.Recast.Node.Bind
variable [View]
variable {m : World} {t : Tree} {ρ σ : Nat → m.R.Word} {a b : m.R.Word}

omit [View] in
theorem Valid.name (h : Valid t ρ) (i : Nat) (hi : i ∈ t.used) : (ρ i).isName := by
  by_cases e : i = 0
  · subst i
    exact h.1.1
  exact (h.2 i hi e).1.1

omit [View] in
private theorem recognize (h : Valid t ρ) (g : Valid t σ)
    (e : t.eval ρ ⋄ a = t.eval σ ⋄ b) :
    a = b ∧ ∀ j ∈ t.used, ρ j = σ j := by
  induction t generalizing a b with
  | input i =>
    obtain ⟨u,v⟩ := FragWord.Word.name_prefix m.ind
      (h.name i (List.mem_singleton.mpr rfl)) (g.name i (List.mem_singleton.mpr rfl)) e
    exact ⟨v,fun _ hj => (List.mem_singleton.mp hj).symm ▸ u⟩
  | lit | fixed => exact ⟨m.stream.leftCancel e,by simp [Tree.used]⟩
  | one d x ih =>
    rw [Tree.eval,Tree.eval,assoc,assoc] at e
    exact ih h g (m.stream.leftCancel e)
  | two d x y ih jh =>
    rw [Tree.eval,Tree.eval,assoc,assoc,assoc,assoc] at e
    simp only [Valid,Tree.used,List.forall_mem_append] at h g ⊢
    obtain ⟨e,u⟩ := ih ⟨h.1,h.2.1⟩ ⟨g.1,g.2.1⟩ (m.stream.leftCancel e)
    obtain ⟨e,v⟩ := jh ⟨h.1,h.2.2⟩ ⟨g.1,g.2.2⟩ e
    exact ⟨e,u,v⟩
  | three d x y z ih jh kh =>
    simp only [Tree.eval,assoc] at e
    simp only [Valid,Tree.used,List.forall_mem_append] at h g ⊢
    obtain ⟨e,u⟩ := ih ⟨h.1,h.2.1.1⟩ ⟨g.1,g.2.1.1⟩ (m.stream.leftCancel e)
    obtain ⟨e,v⟩ := jh ⟨h.1,h.2.1.2⟩ ⟨g.1,g.2.1.2⟩ e
    obtain ⟨e,w⟩ := kh ⟨h.1,h.2.2⟩ ⟨g.1,g.2.2⟩ e
    exact ⟨e,⟨u,v⟩,w⟩

theorem unique (_ht : t ∈ patterns) (h : Valid t ρ) (g : Valid t σ)
    (e : t.eval ρ = t.eval σ) : ∀ j ∈ t.used, ρ j = σ j :=
  (recognize h g (congrArg (fun v => v ⋄ m.stream.empty) e)).2

end SIT.Sharp.Recast.Node.Bind
