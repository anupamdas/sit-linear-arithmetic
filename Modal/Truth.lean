import Modal.Literal

/-! # Nested arithmetic realisation for the two fixed boxes -/
namespace SIT.Modal
open Blocks SIT.Semantics
open Rank.Joint (F)
open Rank.Segmented (D)
open Expr
noncomputable section

def PL (a : Form) := ∀ s, Sub s → Proves S (ar s a)

theorem soundness {a : Form} (p : L a) : PL a := by
  intro s t
  induction p with
  | @pc a h =>
    apply complete (arithmetic t a).1
    intro Z _ M _ σ
    exact h (fun b => M.sat σ (ar s b)) ⟨fun g => g (fun _ => rfl),
      fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  | extra e =>
    cases e with
    | kd a b => exact Rank.Engine.d2 (ar s a) (ar s b)
    | inclusion a => exact Rank.Whole.flat_to_segmented (ar s a)
  | mp _ _ p q => exact Rank.Joint.standard_closed.mp _ _ p q
  | nec j _ h =>
    cases j with
    | flat => exact Rank.Whole.d1 h
    | seg => exact Rank.Engine.laws.d1 _ h

variable {w : World} {n : ℕ} {Y : Fm → Prop} {Z : Type} {M : Str Z}

structure AtDepth (w : World) (n : ℕ) (M : Str Z) : Prop where
  model : RelModels M
  markers : ∀ i, M.Valid (delta i)
  truth : ∀ a, depth a ≤ n → ∀ σ, M.sat σ (star a) ↔ w.has a

def Realised (n : ℕ) :=
  ∀ w : World, ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), AtDepth w n M

/-- Only smaller modal depth can require the use of necessitation here. -/
def Reflection (n : ℕ) :=
  ∀ a, depth a < n → Proves S (star a) → L a

def select (w : World) (n : ℕ) (A : Fm) :=
  Proves S A ∨ (∃ i, A = delta i ∧ w.has (var i)) ∨
    ∃ a, A = star a ∧ depth a < n ∧ w.has (box .flat a)

theorem theta_missing (i : ℕ) : ¬select w n (theta i) := by
  rintro (p|⟨j,e,_⟩|⟨a,e,_⟩)
  · exact theta_unprovable i p
  · cases e
  · exact noTheta a i e.symm

theorem delta_selected (i : ℕ) : select w n (delta i) ↔ w.has (var i) := by
  refine ⟨?_,fun h => Or.inr (Or.inl ⟨i,rfl,h⟩)⟩
  rintro (p|⟨j,e,h⟩|⟨a,e,_⟩)
  · exact (delta_unprovable i p).elim
  · exact delta_inj e ▸ h
  · exact (noDelta a i e.symm).elim

theorem flat_selected (r : Reflection n) (a : Form) (u : depth a < n) :
    select w n (star a) ↔ w.has (box .flat a) := by
  refine ⟨?_,fun h => Or.inr (Or.inr ⟨a,rfl,u,h⟩)⟩
  rintro (p|⟨i,e,_⟩|⟨b,e,_,h⟩)
  · exact w.theory.thm (.nec .flat (r a u p))
  · exact (noDelta a i e).elim
  · exact star_injective e ▸ h

structure Suitable (w : World) (n : ℕ) (Y : Fm → Prop) : Prop where
  closed : Closed Y
  markers : ∀ i, Y (delta i)
  reads : ∀ a, depth a < n → (Y (star a) ↔ w.has (box .seg a))

theorem Suitable.admissible (y : Suitable w n Y) :
    Rank.Joint.Admissible (select w n) Y := by
  refine ⟨fun _ p => Or.inl p,?_,y.closed⟩
  rintro _ (p|⟨i,rfl,_⟩|⟨a,rfl,d,h⟩)
  · exact y.closed.thm _ p
  · exact y.markers i
  · exact (y.reads a d).mpr (w.theory.mp (w.theory.thm (.extra (.inclusion a))) h)

theorem truth_lemma (r : Reflection n) (y : Suitable w n Y)
    (h : RelModels M) (x : IsTrace M F (select w n)) (z : IsTrace M D Y) :
    AtDepth w n M := by
  refine ⟨h,fun i σ p => theta_missing i ((x _ σ).mp p),?_⟩
  intro a
  induction a with
  | falsity =>
    intro _ σ
    exact iff_of_false (fun g => g (fun _ => rfl)) w.bool.ff
  | var i =>
    intro _ σ
    exact (x _ σ).trans (delta_selected i)
  | neg a ih =>
    intro e σ
    exact (not_congr (ih e σ)).trans (w.bool.no a).symm
  | arr a b i j =>
    intro e σ
    obtain ⟨u,v⟩ := max_le_iff.mp (show max (depth a) (depth b) ≤ n from e)
    exact (imp_congr (i u σ) (j v σ)).trans (w.bool.arrow a b).symm
  | box k a _ =>
    intro e σ
    have d : depth a < n := e
    cases k with
    | flat => exact (x _ σ).trans (flat_selected r a d)
    | seg => exact (z _ σ).trans (y.reads a d)

theorem build (r : Reflection n) (f : ∀ w, ∃ Y, Suitable w n Y) : Realised n := by
  intro w
  obtain ⟨Y,y⟩ := f w
  obtain ⟨Z,t,M,h,x,z⟩ := (Rank.Joint.traces _ _).mpr y.admissible
  exact ⟨Z,t,M,truth_lemma r y h x z⟩

/-- Intersection over all suitable models of all canonical successors.
The empty intersection is the full set. -/
def successors (w : World) (n : ℕ) (b : Fm) :=
  ∀ v, Rel w v → ∀ (Z : Type) (_ : Nonempty Z) (M : Str Z), AtDepth v n M → M.Valid b

theorem nextY (h : Realised n) (w : World) : Suitable w (n+1) (successors w n) := by
  constructor
  · constructor
    · exact fun _ p _ _ _ _ _ t => sound t.model p
    · exact fun _ _ f g v r Z q M t σ => f v r Z q M t σ (g v r Z q M t σ)
    · exact fun i _ f v r Z q M t σ a => f v r Z q M t (set σ i a)
  · exact fun i _ _ _ _ _ t => t.markers i
  intro a d
  rw [canonical]
  constructor
  · intro y v r
    obtain ⟨Z,⟨j⟩,M,t⟩ := h v
    exact (t.truth a (Nat.le_of_lt_succ d) (fun _ => j)).mp (y v r Z ⟨j⟩ M t _)
  · exact fun p v r _ _ _ t σ => (t.truth a (Nat.le_of_lt_succ d) σ).mpr (p v r)

theorem reflect_next (h : Realised n) : Reflection (n+1) := by
  intro a d p
  apply every
  intro w
  obtain ⟨Z,⟨i⟩,M,t⟩ := h w
  exact (t.truth a (Nat.le_of_lt_succ d) (fun _ => i)).mp (sound t.model p _)

theorem realise (n : ℕ) : Realised n := by
  induction n with
  | zero =>
    apply build (fun _ h => (Nat.not_lt_zero _ h).elim)
    exact fun _ => ⟨fun _ => True,all_closed,fun _ => trivial,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih => exact build (reflect_next ih) fun w => ⟨_,nextY ih w⟩

theorem uniform (a : Form) : L a ↔ Proves S (star a) :=
  ⟨fun p => soundness p witness witness_sentences,
    reflect_next (realise (depth a)) a (Nat.lt_succ_self _)⟩

theorem joint_logic (a : Form) : PL a ↔ L a :=
  ⟨fun p => (uniform a).mpr (p witness witness_sentences),soundness⟩

end
end SIT.Modal
