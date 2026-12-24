import SIT.SharpAxiomSound

/-!
# A finite list of literal axiom blocks

The list of variables is chosen before the wrapper. For any permitted
wrapper the block lists and their cost bound are chosen before the model
and the proof. They are ordinary lists of formulas in the auxiliary
language. Printing happens only after selecting the description words.
-/
namespace SIT.Sharp.Axiom
open Words Syntax
open FragModal.Model (cost)

structure Script (W : List Nat) where
  scheme : Scheme
  good : scheme.good
  rows : List F
  works : Works (scheme.ps.map (·.subst (SIT.pass W 0)))
    (scheme.star.subst (SIT.pass W 0)) rows

private theorem scripts_for (xs : List Scheme) (ok : ∀ s ∈ xs, s.good) :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ 0 → x ∈ W) →
      ∃ ys : List (Script W), ∀ s ∈ xs, ∃ b ∈ ys, b.scheme = s := by
  induction xs with
  | nil => exact ⟨[],fun _ _ => ⟨[],by simp⟩⟩
  | cons s xs ih =>
    rw [List.forall_mem_cons] at ok
    obtain ⟨a,h⟩ := literal_template (Scheme.provable ok.1) 0
    obtain ⟨b,g⟩ := ih ok.2
    refine ⟨a ++ b,?_⟩
    intro W hw
    obtain ⟨ds,works⟩ := h W (fun x hx => hw x (List.mem_append_left _ hx))
    obtain ⟨ys,lookup⟩ := g W (fun x hx => hw x (List.mem_append_right _ hx))
    let item : Script W := ⟨s,ok.1,ds,works⟩
    refine ⟨item::ys,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨item,List.mem_cons_self ..,rfl⟩
    obtain ⟨i,hi,e⟩ := lookup t ht
    exact ⟨i,List.mem_cons_of_mem _ hi,e⟩

theorem scripts :
    ∃ names : List Nat, ∀ W : List Nat, (∀ x ∈ names, x ≠ 0 → x ∈ W) →
      ∃ (ys : List (Script W)) (C : Nat), (∀ b ∈ ys, cost b.rows ≤ C) ∧
        ∀ {m : World} {a : m.R.Word}, (labels m).ax a →
          (∃ B ∈ T0.axioms, a = m.R.word (word B)) ∨
          ∃ b ∈ ys, ∃ ρ : Env m, b.scheme.root.checks ρ ∧
            b.scheme.sep ρ ∧ b.scheme.root.eval ρ = a := by
  obtain ⟨xs,ok,cover⟩ := schemes
  obtain ⟨names,h⟩ := scripts_for xs ok
  refine ⟨names,?_⟩
  intro W hw
  obtain ⟨ys,lookup⟩ := h W hw
  refine ⟨ys,(ys.map (fun b => cost b.rows)).sum,?_,?_⟩
  · intro b hb
    clear lookup
    induction ys with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Nat.le_add_right _ _
      exact Nat.le_trans (ih hb) (Nat.le_add_left _ _)
  intro m a ha
  rw [labels,Matcher.labels_eq] at ha
  rcases cover (m := m) ha with h|⟨s,hs,e⟩
  · exact Or.inl h
  obtain ⟨b,hb,rfl⟩ := lookup s hs
  exact Or.inr ⟨b,hb,e⟩

end SIT.Sharp.Axiom
