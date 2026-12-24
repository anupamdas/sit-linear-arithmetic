import SIT.FragCalc
import SIT.AuxSemantics
import SIT.ModelSound

/-!
# Soundness for arbitrary selected induction classes

A single argument covers both ordinary and auxiliary derivations.
The predicate letters have arbitrary interpretations, including in the
soundness proof for vacuity and congruence.
-/
namespace SIT.FragCalc
open Semantics
open Aux (sat sat_embed sat_ex)

variable {D P : Type} {ι : Fm → Bool} {M : Str D} {b : List Fm} {Γ p : List (Form P)}
    {a : Form P}

def Valid (M : Str D) (U : P → D → Prop) (a : Form P) := ∀ σ, sat M U σ a

def Models (M : Str D) (U : P → D → Prop) (Γ : List (Form P)) :=
  ∀ a ∈ Γ, Valid M U a

variable (U : P → D → Prop)

private theorem current (σ : Val D) (x : Nat) : set σ x (σ x) = σ := by
  funext i
  by_cases h : i = x
  · subst i; simp
  · simp [h]

private theorem twice (σ : Val D) (x : Nat) (u v : D) :
    set (set σ x u) x v = set σ x v := by
  funext i
  by_cases h : i = x <;> simp [Semantics.set, h]

private theorem commute (σ : Val D) {x y : Nat} (h : x ≠ y) (u v : D) :
    set (set σ x u) y v = set (set σ y v) x u := by
  funext i
  by_cases hi : i = x
  · subst i; simp [h]
  · simp [Semantics.set, hi]


theorem ax_valid (hb : M.Models b) (hi : Induction ι M) (h : Ax ι b P a) :
    Valid M U a := by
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
    apply (sat_ex M U _ _ _).mpr
    exact ⟨σ y, by simp [Form.eq, sat, Str.atomic, Ne.symm h]⟩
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
  | holeCong i x y => exact fun hxy => Eq.mp (congrArg (U i) hxy)
  | atomVac A x hx =>
    intro ha u
    apply (M.atomic_congr A (σ := σ) (τ := set σ x u) ?_).mp ha
    intro i hi
    exact (set_other (show i ≠ x from fun e => hx (e ▸ hi)) _ _).symm
  | holeVac i x w h =>
    intro val u
    change U i (set σ w u x)
    rwa [set_other (Ne.symm h)]

  | bd x y A _ => simp only [sat, Str.atomic, set_self]
  | basic A ha => exact (sat_embed M U σ A).mpr (hb A ha σ)
  | ind A hbd hw hf => exact (sat_embed M U σ A.inductionAx).mpr (hi A hbd hw hf σ)

theorem step_valid (hb : M.Models b) (hi : Induction ι M)
    (hΓ : Models M U Γ) (h : Replay.Step (H ι b P) Γ a) : Valid M U a := by
  cases h with
  | ax ha => exact ax_valid U hb hi ha
  | mp ha hab => exact fun σ => hΓ _ hab σ (hΓ _ ha σ)
  | gen x ha => exact fun σ u => hΓ _ ha (set σ x u)

theorem derivation_valid (hb : M.Models b) (hi : Induction ι M)
    (hΓ : Models M U Γ) (d : Replay.Derivation (H ι b P) Γ p) : Models M U p := by
  induction d with
  | nil => intro _ h; cases h
  | @snoc q A _ step ih =>
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih _ h
    · have he : a = A := by simpa using h
      subst a
      apply step_valid U hb hi _ step
      intro B hB
      exact (List.mem_append.mp hB).elim (hΓ B) (ih B)

theorem sound_aux (hb : M.Models b) (hi : Induction ι M) (h : Provable ι b a) :
    Valid M U a := by
  obtain ⟨_, d⟩ := h
  exact derivation_valid U hb hi (by intro _ he; cases he) d _ (by simp)


theorem sound (hb : M.Models b) (hi : Induction ι M)
    {z : Fm} (h : Provable ι b z) : M.Valid z := by
  let U : Empty → D → Prop := fun i => nomatch i
  intro σ
  apply (sat_embed M U σ z).mp
  rw [Form.embed_empty]
  exact sound_aux U hb hi h σ

end SIT.FragCalc
