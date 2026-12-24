import SIT.Validity

/-!
# Soundness of Hilbert derivations in arbitrary arithmetic structures

Every axiom is valid under every assignment. A proof segment may also
refer to earlier lines, which must be valid under all assignments for
the generalization rule. The finite list of base axioms is arbitrary.
-/

namespace SIT.Semantics.Str

variable {D : Type} {M : Str D} {b Γ p : List Fm} {a : Fm}

private theorem current (σ : Val D) (x : Nat) : set σ x (σ x) = σ := by
  funext i
  by_cases h : i = x
  · subst i; simp
  · simp [h]

private theorem twice (σ : Val D) (x : Nat) (u v : D) :
    set (set σ x u) x v = set σ x v := by
  funext i
  by_cases h : i = x <;> simp [set, h]

private theorem commute (σ : Val D) {x y : Nat} (h : x ≠ y) (u v : D) :
    set (set σ x u) y v = set (set σ y v) x u := by
  funext i
  by_cases hi : i = x
  · subst i; simp [h]
  · simp [set, hi]

theorem coord_congr (M : Str D) (c : Coord) (σ : Val D) {x y : Nat} (he : σ x = σ y) :
    M.atomic σ (c.fill x) ↔ M.atomic σ (c.fill y) := by
  cases c <;> simp [Coord.fill, atomic, he]

/-- The bound on the right is evaluated under the new assignment.
This identity also holds when both variable names coincide. -/
theorem sat_bd_expand (M : Str D) (σ : Val D) (x y : Nat) (A : Fm) :
    M.sat σ (.bd x y A) ↔ M.sat σ (.all x (.imp (.atom (.le x y)) A)) := by
  simp only [sat, atomic, set_self]

theorem ax_valid (hb : M.Models b) (hi : M.Induction) (h : Ax b Empty a) :
    M.Valid a := by
  intro σ
  cases h with
  | k => exact fun ha _ => ha
  | s => exact fun habc hab ha => habc ha (hab ha)
  | cl => exact fun h hb => Classical.byContradiction fun na => h na hb
  | iL => exact fun h => h.mp
  | iR => exact fun h => h.mpr
  | iI => exact fun f g => ⟨f, g⟩
  | dist => exact fun h ha n => h n (ha n)
  | t x A =>
    intro h
    simpa only [current] using h (σ x)
  | four x A =>
    intro h u v
    rw [twice]
    exact h v
  | comm x y A =>
    intro h v u
    by_cases e : x = y
    · subst y
      exact h v u
    · rw [← commute σ e u v]
      exact h u v
  | five x A =>
    intro h u h'
    apply h
    intro v
    simpa only [twice] using h' v
  | eqRefl => exact rfl
  | eqSymm => exact fun e => Eq.symm e
  | eqTrans => exact fun e f => Eq.trans e f
  | den x y h =>
    apply (M.sat_ex _ _ _).mpr
    exact ⟨σ y, by simp [Form.eq, sat, atomic, Ne.symm h]⟩
  | ax12 x y A =>
    intro hxy hy u hu
    by_cases e : x = y
    · subst y
      exact hy u
    · change σ x = σ y at hxy
      change set σ x u x = set σ x u y at hu
      have he : u = σ x := by simpa [Ne.symm e, hxy] using hu
      subst u
      simpa only [current] using hy (σ y)
  | congr c x y => exact fun he => (M.coord_congr c σ he).mp
  | holeCong i => cases i
  | atomVac A x hx =>
    intro ha u
    apply (M.atomic_congr A (σ := σ) (τ := set σ x u) ?_).mp ha
    intro i hi
    exact (set_other (show i ≠ x from fun e => hx (e ▸ hi)) _ _).symm
  | holeVac i => cases i
  | bd x y A _ => exact M.sat_bd_expand σ x y A
  | basic A ha => simpa only [Form.embed_empty] using hb A ha σ
  | ind A hbd hf => simpa only [Form.embed_empty] using hi A hbd hf σ

theorem step_valid (hb : M.Models b) (hi : M.Induction)
    (hΓ : M.Models Γ) (h : Replay.Step (H b Empty) Γ a) : M.Valid a := by
  cases h with
  | ax ha => exact ax_valid hb hi ha
  | mp ha hab => exact fun σ => hΓ _ hab σ (hΓ _ ha σ)
  | gen x ha => exact fun σ u => hΓ _ ha (set σ x u)

theorem derivation_valid (hb : M.Models b) (hi : M.Induction)
    (hΓ : M.Models Γ) (d : Replay.Derivation (H b Empty) Γ p) : M.Models p := by
  induction d with
  | nil => intro _ h; cases h
  | @snoc q A _ step ih =>
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih _ h
    · have he : a = A := by simpa using h
      subst a
      apply step_valid hb hi _ step
      intro B hB
      exact (List.mem_append.mp hB).elim (hΓ B) (ih B)

theorem sound_of_models (hb : M.Models b) (hi : M.Induction) (h : Provable b a) :
    M.Valid a := by
  obtain ⟨_, d⟩ := h
  exact derivation_valid hb hi (by intro _ he; cases he) d _ (by simp)

theorem sound (hb : M.Models Arithmetic.base) (hi : M.Induction) {a : Fm}
    (h : Provable Arithmetic.base a) : M.Valid a :=
  sound_of_models hb hi h

end SIT.Semantics.Str
