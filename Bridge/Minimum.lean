import Bridge.Levels

/-!
# Minimization in the first interpreted arithmetic

The size of the witness is arbitrary there. The argument uses only
bounded induction obtained by the length rebound in the outer model.
-/
namespace SIT.Sharp.Recast
open Semantics FragBuss
open _root_.Blocks.Local (slots arity)
noncomputable section
variable {D : Type} (R : Ops D)

private theorem agreeTerm (s : Term) {σ τ : Val D} (h : ∀ i, i < slots s → σ i = τ i) :
    R.eval σ s = R.eval τ s := by
  induction s with
  | var i => exact h _ (Nat.lt_succ_self _)
  | zero | one => rfl
  | succ | half | len => rename_i _ ih; simp only [Ops.eval,ih h]
  | add | mul | msp =>
    rename_i _ _ l r
    simp only [slots] at h
    simp only [Ops.eval,l (fun i g => h i (Nat.lt_of_lt_of_le g (Nat.le_max_left ..))),
      r (fun i g => h i (Nat.lt_of_lt_of_le g (Nat.le_max_right ..)))]

private theorem agree (s : Formula) {σ τ : Val D} (h : ∀ i, i < arity s → σ i = τ i) :
    R.sat σ s ↔ R.sat τ s := by
  have ext {v : Nat} {ρ δ : Val D} (e : ∀ i, i<v → ρ i=δ i) (k : Nat) (x : D) :
      ∀ i, i<v → set ρ k x i=set δ k x i := by
    intro i hi; by_cases b : i=k <;> simp [Semantics.set,b,e i hi]
  induction s generalizing σ τ with
  | eq t u | le t u =>
    simp only [arity] at h
    simp only [Ops.sat,agreeTerm R t (σ := σ) (τ := τ)
      (fun i g => h i (Nat.lt_of_lt_of_le g (Nat.le_max_left ..))),
      agreeTerm R u (σ := σ) (τ := τ) (fun i g => h i (Nat.lt_of_lt_of_le g (Nat.le_max_right ..)))]
  | imp | iff =>
    rename_i _ _ l r
    simp only [arity] at h
    simp only [Ops.sat,l (σ := σ) (τ := τ) (fun i g => h i (Nat.lt_of_lt_of_le g (Nat.le_max_left ..))),
      r (σ := σ) (τ := τ) (fun i g => h i (Nat.lt_of_lt_of_le g (Nat.le_max_right ..)))]
  | neg _ ih => exact not_congr (ih h)
  | all k _ ih => exact forall_congr' fun x => ih (ext h k x)
  | ex k _ ih => exact exists_congr fun x => ih (ext h k x)
  | ball k t a ih | bex k t a ih =>
    simp only [arity] at h
    have ht (x : D) := agreeTerm R t (ext (fun i g =>
      h i (Nat.lt_of_lt_of_le g (Nat.le_max_left ..))) k x)
    have ha (x : D) := ih (ext (fun i g => h i (Nat.lt_of_lt_of_le g (Nat.le_max_right ..))) k x)
    simp only [Ops.sat,ht,ha]

theorem Outside.min (m : Outside) {f : Formula} (hb : f.bounded = true) (a : Fm)
    (u : ∃ p, m.down.Matrix f a p) :
    ∃ p, m.down.Matrix f a p ∧ ∀ q, m.down.Matrix f a q → m.down.O.le p q := by
  let S := m.down.O
  let d := m.down.h.discrete
  let k := arity f+1
  let b := m.down.std.emb (Words.code a)
  let A := Formula.ball 0 (.var k) (.neg f)
  let σ : Val m.down.D := fun _ => b
  have n : k ≠ 0 := Nat.succ_ne_zero _
  have test (z : m.down.D) :
      S.sat (set σ k z) A ↔ ∀ x, S.le x z → ¬m.down.Matrix f a x := by
    simp only [A,Ops.sat,Ops.eval,set_other n,set_self]
    refine forall_congr' fun x => imp_congr_right fun _ => not_congr (agree S f ?_)
    intro i hi
    have e : i ≠ k := by unfold k; omega
    simp only [Semantics.set,Blocks.pair,σ,b,e,↓reduceIte]
  have ha : A.bounded = true := by simp [A,Formula.bounded,Term.omits,Ne.symm n,hb]
  apply Classical.byContradiction
  intro p
  have z : S.sat (set σ k S.zero) A := by
    apply (test _).mpr
    intro x hx e
    exact p ⟨x,e,fun y _ => d.trans hx (d.least y)⟩
  have g (x : m.down.D) (h : S.sat (set σ k x) A) : S.sat (set σ k (S.succ x)) A := by
    apply (test _).mpr
    intro y hy e
    exact p ⟨y,e,fun q v => d.trans hy (d.discrete fun le => (test _).mp h _ le v)⟩
  obtain ⟨x,hx⟩ := u
  have r := m.U.bounded_ind m.h m.poly (Blocks.Cut.initial_inner _ _)
    (Blocks.Cut.has_lengths _ _) A ha k σ z g x
  exact (test _).mp r x (d.refl _) hx

end
end SIT.Sharp.Recast

