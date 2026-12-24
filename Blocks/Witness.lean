import Blocks.Presentation

/-!
# The functional syntax of a block checker

Variables 0 and 1 are p and a. The next k variables hold the bit
tapes, each at most p^8. Any local variables of the matrix are bound
by lengths. The semantic unfolding is uniform even without induction.
-/
namespace Blocks
open SIT SIT.FragBuss SIT.Semantics

def squareTerm (t : Term) : Term := .mul t t
def tapeCap : Term := squareTerm (squareTerm (squareTerm (.var 0)))

def aux (a : Formula) : Nat → Formula
  | 0 => a
  | k+1 => .bex (k+2) tapeCap (aux a k)

theorem cap_fresh (k : Nat) : tapeCap.omits (k+2) = true := by
  simp [tapeCap,squareTerm,Term.omits]

theorem aux_bounded (a : Formula) (k : Nat) : (aux a k).bounded = a.bounded := by
  induction k with
  | zero => rfl
  | succ k ih => simp [aux,Formula.bounded,cap_fresh,ih]

variable {D : Type} {R : Ops D} {a : Formula} {k : Nat} {x y : D} {σ τ : Val D}

def Varies (R : Ops D) (σ τ : Val D) (k : Nat) :=
  (∀ i, i < 2 ∨ k+2 ≤ i → τ i = σ i) ∧
    ∀ i, 2 ≤ i → i < k+2 → R.le (τ i) (R.eval σ tapeCap)

theorem cap_shift (R : Ops D) (σ : Val D) (k : Nat) (v : D) :
    R.eval (set σ (k+2) v) tapeCap = R.eval σ tapeCap :=
  R.eval_set _ _ _ _ (cap_fresh k)

theorem vary : Varies R σ τ (k+1) ↔
    ∃ v, R.le v (R.eval σ tapeCap) ∧ Varies R (set σ (k+2) v) τ k := by
  constructor
  · rintro ⟨e,f⟩
    refine ⟨τ (k+2),f _ (by omega) (by omega),?_,?_⟩
    · intro i h
      by_cases g : i = k+2
      · rw [g,set_self]
      rw [set_other g]
      exact e _ (by omega)
    · intro i l u
      rw [cap_shift]
      exact f _ l (by omega)
  · rintro ⟨v,r,e,f⟩
    constructor
    · intro i h
      rw [e _ (by omega),set_other (by omega : i ≠ k+2)]
    · intro i l u
      by_cases g : i = k+2
      · rw [g,e _ (by omega),set_self]
        exact r
      · rw [← cap_shift R σ k v]
        exact f _ l (by omega)

theorem sat_aux : R.sat σ (aux a k) ↔ ∃ τ, Varies R σ τ k ∧ R.sat τ a := by
  induction k generalizing σ with
  | zero =>
    constructor
    · exact fun h => ⟨σ,⟨fun _ _ => rfl,fun _ _ _ => by omega⟩,h⟩
    rintro ⟨τ,⟨e,_⟩,h⟩
    have eq : τ = σ := funext fun i => e i (by omega)
    exact eq ▸ h
  | succ k ih =>
    simp only [aux,Ops.sat,cap_shift,ih,vary]
    constructor
    · rintro ⟨v,l,τ,e,q⟩
      exact ⟨τ,⟨v,l,e⟩,q⟩
    rintro ⟨τ,⟨v,l,e⟩,q⟩
    exact ⟨v,l,τ,e,q⟩

structure Scheme where
  k : Nat
  matrix : Formula
  sharp : OnlyLengths matrix

namespace Scheme
variable (s : Scheme)

def formula := aux s.matrix s.k

theorem bounded : s.formula.bounded = true := by
  rw [formula,aux_bounded]
  have h := s.sharp
  generalize s.matrix = a at h ⊢
  induction a with
  | eq | le => rfl
  | all | ex => contradiction
  | neg a ih => exact ih h
  | imp a b ia ib | iff a b ia ib => simp [Formula.bounded,ia h.1,ib h.2]
  | bex i t a ih | ball i t a ih => simp [Formula.bounded,h.1,ih h.2.2]

def Checks (R : Ops D) (x y : D) (τ : Val D) :=
  Varies R (pair x y) τ s.k ∧ R.sat τ s.matrix

theorem tests : R.sat (pair x y) s.formula ↔ ∃ τ, s.Checks R x y τ := sat_aux

theorem presentation : ∃ t : Graph.Test, Reads s.formula t.check :=
  represent s.bounded

end Scheme
end Blocks

