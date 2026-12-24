import Bridge.AxiomNodes
import Bridge.DataForm

/-!
# Substituting actual table entries into an axiom diagram

For a line of nonstandard length, every displayed name or formula is
a subword of that line. Its description hence fits the uniform linear
budget for the line. The raw argument is read by removing the fixed
prefix. Unused letters can take the raw argument at the root.
-/
namespace SIT.Sharp.Recast.Axiom
variable [View]
open Grammar Words Build FragLengthGraph
open Recast.Names (Valid wrappedWord)
noncomputable section
variable {m : World} {p x y : m.R.Word} {k : Nat} {W : List Nat}
    {u : Data p k W} {ρ f : Env m} {a b c : Term} {d : Tok}

def rate (W : List Nat) := max (Build.rate W) (Recast.Names.layout W).rate

omit [View] in
theorem Term.root_in (r : Term) : r ∈ r.subs := by
  cases r <;> simp [subs]

private theorem name_raw (h : u.name x y) : ∃ a, y = wrappedWord W a ∧ Valid a := by
  obtain ⟨i,_,le,hi⟩ := h
  obtain ⟨a,ha⟩ := Recast.Names.Raw.total u.names W le
  exact ⟨a,hi.unique u.names le ha,ha.valid u.names le⟩

private theorem shrink {v z : m.R.Word} {C : Nat} (e : C ≤ rate W)
    (h : Bounded C x y) (eq : y = wrappedWord W v) (le : Inside x z) :
    Bounded (rate W) z v := by
  apply m.R.trans _ (m.R.trans h (m.R.mul_le_mul ((m.R.le _ _).mpr e) ((size_le _ _).mpr le.le)))
  rw [eq]
  exact (size_le _ _).mpr (FragWord.Word.right_le_cat_scale m.ind _ _)

private theorem at_site (u : Data p k W)
    (h : a.Site p k ρ) (le : Inside (a.eval ρ) x) (line : m.stream.member p x) :
    ∃ y, Valid y ∧ Bounded (rate W) x y ∧
      Known u ρ (fun _ => y) a := by
  have ty := h.1
  by_cases hf : a.flag
  · obtain ⟨v,hv⟩ := u.total (h.2.1 hf)
    obtain ⟨y,rfl,hy⟩ := u.unwrap hv
    have bound : Bounded (Build.rate W) (a.eval ρ) (wrappedWord W y) := by
      rw [Bounded,m.h.mul_eq]
      exact u.linear hv
    refine ⟨y,hy,shrink (Nat.le_max_left ..) bound rfl le,?_,?_⟩
    · rw [input,if_pos hf]
      rw [Term.Kind,if_pos hf] at ty
      exact ⟨ty,hv⟩
    · intro pos
      exact ((u.equation hv).resolve_right (fun f => f.1 (.inl (h.2.2 pos)))).2
  · rw [Term.Kind,if_neg hf] at ty
    have s : Inside x p := Mark.base_inside (Mark.root 0 line)
    obtain ⟨v,hv,bv⟩ := Recast.Names.Graph.names u.names W p u.nameBound (a.eval ρ)
      ty ((size_le _ _).mpr (le.trans s).le)
    obtain ⟨y,eq,hy⟩ := name_raw (u := u) hv
    refine ⟨y,hy,shrink (Nat.le_max_right ..) bv eq le,?_,?_⟩
    · rw [input,if_neg hf]
      rw [eq] at hv
      exact ⟨ty,hv⟩
    · intro pos
      cases a <;> simp [Term.level,Term.flag] at hf pos

theorem fill (u : Data p k W) {s : Scheme} (hg : s.good) (h : s.root.checks ρ)
    (depth : 14 ≤ k) (line : m.stream.member p (s.root.eval ρ)) :
    ∃ f : Env m, (∀ i, Valid (f i)) ∧
      (∀ i, Bounded (rate W) (s.root.eval ρ) (f i)) ∧
      ∀ i ∈ s.root.subs, Known u ρ f i := by
  have sites := Term.sites hg h depth line
  have choices (i : Term) : ∃ y, Valid y ∧ Bounded (rate W) (s.root.eval ρ) y ∧
      (i ∈ s.root.subs → Known u ρ (fun _ => y) i) := by
    by_cases e : i ∈ s.root.subs
    · obtain ⟨y,v,b,g⟩ := at_site u (sites i e).1 (sites i e).2 line
      exact ⟨y,v,b,fun _ => g⟩
    obtain ⟨y,v,b,_⟩ := at_site u (sites _ s.root.root_in).1 (Inside.refl _) line
    exact ⟨y,v,b,fun he => (e he).elim⟩
  exact ⟨fun i => (choices i).choose,fun i => (choices i).choose_spec.1,
    fun i => (choices i).choose_spec.2.1,fun i => (choices i).choose_spec.2.2⟩

end
end SIT.Sharp.Recast.Axiom
