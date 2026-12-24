import SIT.Semantics
import SIT.Structural

/-!
# From one assignment to validity

We can generalize a Hilbert proof over all names occurring in its
conclusion. Satisfaction of every well-formed theorem at one assignment
therefore gives satisfaction at every assignment.
-/

namespace SIT.Semantics.Str

open Form

variable {D : Type} (M : Str D)

theorem atomic_congr (a : Atom) {σ τ : Val D}
    (agree : ∀ i ∈ a.vars, σ i = τ i) :
    M.atomic σ a ↔ M.atomic τ a := by
  cases a <;> simp [Atom.vars] at agree <;> simp [atomic, agree]

/-- Values at names with no free occurrence do not affect satisfaction. -/
theorem sat_free (a : Fm) {σ τ : Val D}
    (agree : ∀ i, ¬ a.Fresh i → σ i = τ i) :
    M.sat σ a ↔ M.sat τ a := by
  induction a generalizing σ τ with
  | atom a => exact M.atomic_congr a (fun i hi => agree i (fun hf => hf hi))
  | hole i => cases i
  | neg a ih => exact not_congr (ih agree)
  | imp a b ia ib | iff a b ia ib =>
    have ha := ia (σ := σ) (τ := τ) (fun i hi => agree i (fun hf => hi hf.1))
    have hb := ib (σ := σ) (τ := τ) (fun i hi => agree i (fun hf => hi hf.2))
    simp only [sat, ha, hb]
  | all x a ih =>
    apply forall_congr'
    intro n
    apply ih
    intro i hi
    by_cases e : i = x
    · simp [e]
    · simp [set, e, agree i (fun hf => hi (Or.resolve_left hf e))]
  | bd x y a ih =>
    apply forall_congr'
    intro n
    have hy : σ y = τ y := agree y (fun hf => hf.1 rfl)
    have ha : M.sat (set σ x n) a ↔ M.sat (set τ x n) a := by
      apply ih
      intro i hi
      by_cases e : i = x
      · simp [e]
      · simp [set, e, agree i (fun hf => hi (Or.resolve_left hf.2 e))]
    rw [ha]
    simp [set, hy]

variable {b : List Fm} {σ : Val D}

private theorem close_provable (L : List Nat) {a : Fm} (hw : a.WF) (ha : Provable b a) :
    (L.foldr Form.all a).WF ∧ Provable b (L.foldr Form.all a) := by
  induction L with
  | nil => exact ⟨hw, ha⟩
  | cons x xs ih => exact ⟨ih.1, ih.2.gen x⟩

private theorem specialize_all (L : List Nat) (a : Fm) (τ : Val D)
    (h : M.sat σ (L.foldr Form.all a))
    (agree : ∀ i, i ∉ L → ¬ a.Fresh i → σ i = τ i) :
    M.sat τ a := by
  induction L generalizing σ with
  | nil => exact (M.sat_free a (fun i => agree i (by simp))).mp h
  | cons x xs ih =>
    apply ih (σ := set σ x (τ x)) (h (τ x))
    intro i hi hf
    by_cases e : i = x
    · simp [e]
    · rw [set_other e]
      exact agree i (by simp [e,hi]) hf

theorem valid_of_world
    (truth : ∀ a : Fm, a.WF → Provable b a → M.sat σ a)
    (a : Fm) (hw : a.WF) (ha : Provable b a) : M.Valid a := by
  obtain ⟨hw',ha'⟩ := close_provable a.vars hw ha
  intro τ
  apply M.specialize_all a.vars a τ (truth _ hw' ha')
  intro i hi hf
  exact (hf (fresh_of_not_mem_vars hi)).elim

theorem induction_of_world
    (truth : ∀ a : Fm, a.WF → Provable b a → M.sat σ a) : M.Induction := by
  intro a hb hf
  apply M.valid_of_world truth
  · simp [inductionAx, conj, Form.eq, WF, bounded_wf hb]
  · simpa only [embed_empty] using
      (Provable.ax (P := Empty) (b := b) (.ind a hb hf))

/-- A computable test for the binder side conditions in the finite base. -/
private def good : Fm → Bool
  | .atom _ => true
  | .hole i _ => nomatch i
  | .neg a | .all _ a => good a
  | .imp a b | .iff a b => good a && good b
  | .bd x y a => (x != y) && good a

private theorem good_iff (a : Fm) : good a = true ↔ a.WF := by
  induction a with
  | hole i => cases i
  | _ => simp_all [good, WF]

private theorem base_good : Arithmetic.base.all good = true := by decide

theorem base_of_world
    (truth : ∀ a : Fm, a.WF → Provable Arithmetic.base a → M.sat σ a) :
    M.Models Arithmetic.base := by
  intro a ha
  apply M.valid_of_world truth
  · exact (good_iff a).mp (List.all_eq_true.mp base_good a ha)
  · simpa only [embed_empty] using (Provable.ax (P := Empty) (.basic a ha))

end SIT.Semantics.Str
