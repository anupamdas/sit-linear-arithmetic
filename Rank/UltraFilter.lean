import Mathlib.Order.Zorn

/-! A free ultrafilter on the natural numbers. -/

namespace Rank.Ultra
noncomputable section

private def Tail (p : ℕ → Prop) := ∃ k, ∀ n ≥ k, p n

private structure Good (F : Set (ℕ → Prop)) : Prop where
  tail : ∀ {p}, Tail p → p ∈ F
  lift : ∀ {p q : ℕ → Prop}, p ∈ F → (∀ n, p n → q n) → q ∈ F
  inter : ∀ {p q}, p ∈ F → q ∈ F → (fun n => p n ∧ q n) ∈ F
  safe : (fun _ => False) ∉ F

private theorem good_tail : Good {p | Tail p} where
  tail := id
  lift := by
    rintro p q ⟨k,h⟩ a
    exact ⟨k,fun i e => a i (h i e)⟩
  inter := by
    rintro p q ⟨k,h⟩ ⟨l,g⟩
    exact ⟨max k l,fun i e => ⟨h i (le_trans (le_max_left ..) e),g i (le_trans (le_max_right ..) e)⟩⟩
  safe := by rintro ⟨k,h⟩; exact h k le_rfl

private theorem maximal_good : ∃ F, Maximal Good F := by
  apply zorn_subset {F | Good F}
  intro c hc chain
  by_cases hn : c.Nonempty
  · obtain ⟨F,hF⟩ := hn
    refine ⟨{p | ∃ G ∈ c, p ∈ G},?_,fun G g p a => ⟨G,g,a⟩⟩
    refine Good.mk (fun e => ⟨F,hF,(show Good F from hc hF).tail e⟩) ?_ ?_ ?_
    · rintro p q ⟨G,hG,e⟩ h
      exact ⟨G,hG,(show Good G from hc hG).lift e h⟩
    · rintro p q ⟨G,hG,e⟩ ⟨H,hH,d⟩
      rcases chain.total hG hH with l|l
      · exact ⟨H,hH,(show Good H from hc hH).inter (l e) d⟩
      · exact ⟨G,hG,(show Good G from hc hG).inter e (l d)⟩
    · rintro ⟨G,hG,e⟩
      exact (show Good G from hc hG).safe e
  · exact ⟨_,good_tail,fun F hF => (hn ⟨F,hF⟩).elim⟩

private def filter := Classical.choose maximal_good
private theorem maximal_filter : Maximal Good filter := Classical.choose_spec maximal_good
private theorem good : Good filter := maximal_filter.1

def Often (p : ℕ → Prop) : Prop := p ∈ filter

namespace Often
variable {p q : ℕ → Prop}

theorem tail (k : ℕ) (h : ∀ n ≥ k, p n) : Often p := good.tail ⟨k,h⟩
theorem all (h : ∀ n, p n) : Often p := tail 0 (fun n _ => h n)
theorem mono (h : Often p) (e : ∀ n, p n → q n) : Often q := good.lift h e
theorem inter (h : Often p) (e : Often q) : Often (fun n => p n ∧ q n) := good.inter h e
theorem not_false : ¬Often (fun _ => False) := good.safe

theorem witness (h : Often p) : ∃ n, p n := by
  by_contra b
  exact not_false (h.mono fun n e => b ⟨n,e⟩)

theorem const {P : Prop} : Often (fun _ => P) ↔ P :=
  ⟨fun h => h.witness.choose_spec,fun h => all (fun _ => h)⟩

private theorem decide (h : ¬Often (fun n => ¬p n)) : Often p := by
  let G : Set (ℕ → Prop) := {q | ∃ t ∈ filter, ∀ i, t i → p i → q i}
  have sub : filter ⊆ G := fun t e => ⟨t,e,fun _ l _ => l⟩
  have g : Good G := by
    refine ⟨fun e => sub (good.tail e),?_,?_,?_⟩
    · rintro a b ⟨t,l,r⟩ d
      exact ⟨t,l,fun i e f => d i (r i e f)⟩
    · rintro a b ⟨t,l,r⟩ ⟨u,j,k⟩
      exact ⟨_,good.inter l j,fun i e f => ⟨r i e.1 f,k i e.2 f⟩⟩
    · rintro ⟨t,l,r⟩
      exact h (good.lift l r)
  apply maximal_filter.2 g sub
  exact ⟨fun _ => True,all (fun _ => trivial),fun _ _ d => d⟩

theorem not_iff : Often (fun n => ¬p n) ↔ ¬Often p := by
  refine ⟨fun l r => not_false ((l.inter r).mono fun _ e => e.1 e.2),fun h => ?_⟩
  by_contra b
  exact h (decide b)

theorem imp_iff : Often (fun n => p n → q n) ↔ (Often p → Often q) := by
  refine ⟨fun h e => (h.inter e).mono fun _ l => l.1 l.2,fun h => ?_⟩
  by_cases e : Often p
  · exact (h e).mono fun _ l _ => l
  · exact (not_iff.mpr e).mono fun _ l d => (l d).elim

theorem congr (h : Often (fun n => p n ↔ q n)) : Often p ↔ Often q :=
  ⟨imp_iff.mp (h.mono fun _ e => e.mp),imp_iff.mp (h.mono fun _ e => e.mpr)⟩

theorem all_iff {a : ℕ → ℕ → Prop} :
    Often (fun i => ∀ x, a i x) ↔ ∀ f : ℕ → ℕ, Often (fun i => a i (f i)) := by
  refine ⟨fun h f => h.mono fun i e => e (f i), fun h => ?_⟩
  have choice : ∀ i, ∃ k, a i k → ∀ x, a i x := by
    intro i
    by_cases b : ∀ x, a i x
    · exact ⟨0,fun _ => b⟩
    · obtain ⟨k,e⟩ := not_forall.mp b
      exact ⟨k,fun l => (e l).elim⟩
  exact (h (fun i => (choice i).choose)).mono (fun i => (choice i).choose_spec)

end Often
end
end Rank.Ultra
