import SIT.Terms

/-!
# Compiling bounded formulas to the relational language

The two bounded binders take a variable for the upper bound. Both
evaluate to false on a repeated variable name. For distinct names the
compiled formulas compare against the unchanged upper bound. Correctness
only requires agreement on the free variables in the original formula.
-/

namespace SIT.DSL
open Semantics

inductive B where
  | eq (a b : Tm)
  | le (a b : Tm)
  | neg (p : B)
  | imp (p q : B)
  | conj (p q : B)
  | all (x y : Nat) (p : B)
  | ex (x y : Nat) (p : B)

namespace B

def eval (τ : Nat → Nat) : B → Prop
  | .eq a b => a.eval τ = b.eval τ
  | .le a b => a.eval τ ≤ b.eval τ
  | .neg p => ¬ p.eval τ
  | .imp p q => p.eval τ → q.eval τ
  | .conj p q => p.eval τ ∧ q.eval τ
  | .all x y p => x ≠ y ∧ ∀ n ≤ τ y, p.eval (Arithmetic.set τ x n)
  | .ex x y p => x ≠ y ∧ ∃ n ≤ τ y, p.eval (Arithmetic.set τ x n)

def vars : B → List Nat
  | .eq a b | .le a b => a.vars ++ b.vars
  | .neg p => p.vars
  | .imp p q | .conj p q => p.vars ++ q.vars
  | .all x y p | .ex x y p => (y :: p.vars).filter (· != x)

def compile : B → Fm
  | .eq a b => a.eqF b
  | .le a b => a.leF b
  | .neg p => .neg p.compile
  | .imp p q => .imp p.compile q.compile
  | .conj p q => Form.conj p.compile q.compile
  | .all x y p =>
    if x = y then Form.bot else .all x (.imp (.atom (.le x y)) p.compile)
  | .ex x y p =>
    if x = y then Form.bot else Form.ex x (Form.conj (.atom (.le x y)) p.compile)

theorem wf (p : B) : p.compile.WF := by
  induction p with
  | eq a b => exact a.eqF_wf b
  | le a b => exact a.leF_wf b
  | neg p ih => exact ih
  | imp p q hp hq | conj p q hp hq => exact ⟨hp, hq⟩
  | all x y p ih | ex x y p ih =>
    rw [compile]
    split
    · exact True.intro
    · exact ⟨True.intro, ih⟩

private theorem bot_fresh (i : Nat) : (Form.bot : Fm).Fresh i := by
  by_cases h : i = 0 <;> simp [Form.bot, Form.Fresh, Form.eq, Atom.vars, h]

private theorem binder_fresh {i x y : Nat} {p : B}
    (ih : i ∉ p.vars → p.compile.Fresh i)
    (h : i ∉ (y :: p.vars).filter (· != x)) :
    i = x ∨ ((Form.atom (.le x y) : Fm).Fresh i ∧ p.compile.Fresh i) := by
  by_cases hi : i = x
  · exact Or.inl hi
  · have h' : i ≠ y ∧ i ∉ p.vars := by simpa [hi] using h
    exact Or.inr ⟨by simp [Form.Fresh, Atom.vars, hi, h'.1], ih h'.2⟩

theorem fresh (p : B) {i : Nat} (h : i ∉ p.vars) : p.compile.Fresh i := by
  induction p with
  | eq a b => exact a.eqF_fresh b h
  | le a b => exact a.leF_fresh b h
  | neg p ih => exact ih h
  | imp p q hp hq | conj p q hp hq =>
    exact ⟨hp (fun e => h (List.mem_append_left _ e)), hq (fun e => h (List.mem_append_right _ e))⟩
  | all x y p ih | ex x y p ih =>
    rw [compile]
    split
    · exact bot_fresh i
    · exact binder_fresh (x := x) (y := y) (p := p) ih h

private theorem updated {D : Type} {M : Str D} (s : Standard M) {x y : Nat}
    {p : B} {σ : Val D} {τ : Nat → Nat} (hne : x ≠ y)
    (h : ∀ i ∈ (y :: p.vars).filter (· != x), σ i = s.emb (τ i)) :
    σ y = s.emb (τ y) ∧
    ∀ n, ∀ i ∈ p.vars, set σ x (s.emb n) i = s.emb (Arithmetic.set τ x n i) := by
  constructor
  · exact h y (by simp [hne.symm])
  · intro n i hi
    by_cases he : i = x
    · subst i
      simp
    · rw [set_other he, Arithmetic.set_other he]
      exact h i (by simp [he, hi])

/-- The guard places every quantified element below a standard element.
The initial segment condition on s then supplies a natural-number witness. -/
theorem correct (p : B) {D : Type} {M : Str D} (s : Standard M)
    (σ : Val D) (τ : Nat → Nat) (h : ∀ i ∈ p.vars, σ i = s.emb (τ i)) :
    M.sat σ p.compile ↔ p.eval τ := by
  induction p generalizing σ τ with
  | eq a b => exact a.eqF_correct b s σ τ h
  | le a b => exact a.leF_correct b s σ τ h
  | neg p ih => exact not_congr (ih σ τ h)
  | imp p q hp hq | conj p q hp hq =>
    have h₁ := hp σ τ (fun i hi => h i (List.mem_append_left _ hi))
    have h₂ := hq σ τ (fun i hi => h i (List.mem_append_right _ hi))
    simp only [compile, eval, Str.sat_conj, Str.sat, h₁, h₂]
  | all x y p ih =>
    by_cases hxy : x = y
    · simp [compile, eval, hxy, Form.bot, Form.eq, Str.sat, Str.atomic]
    obtain ⟨hy, hh⟩ := updated s (p := p) (σ := σ) (τ := τ) hxy h
    simp only [compile, if_neg hxy, eval, and_iff_right hxy, Str.sat, Str.atomic,
      set_self, set_other (Ne.symm hxy), hy]
    constructor
    · intro hall n hn
      exact (ih _ _ (hh n)).mp (hall _ ((s.le _ _).mpr hn))
    · intro hall d hd
      obtain ⟨n, hn, rfl⟩ := s.small d _ hd
      exact (ih _ _ (hh n)).mpr (hall n hn)
  | ex x y p ih =>
    by_cases hxy : x = y
    · simp [compile, eval, hxy, Form.bot, Form.eq, Str.sat, Str.atomic]
    obtain ⟨hy, hh⟩ := updated s (p := p) (σ := σ) (τ := τ) hxy h
    simp only [compile, if_neg hxy, eval, and_iff_right hxy, Str.sat_ex, Str.sat_conj,
      Str.sat, Str.atomic, set_self, set_other (Ne.symm hxy), hy]
    constructor
    · rintro ⟨d, hd, hp⟩
      obtain ⟨n, hn, rfl⟩ := s.small d _ hd
      exact ⟨n, hn, (ih _ _ (hh n)).mp hp⟩
    · rintro ⟨n, hn, hp⟩
      exact ⟨s.emb n, (s.le _ _).mpr hn, (ih _ _ (hh n)).mpr hp⟩

end B
end SIT.DSL
