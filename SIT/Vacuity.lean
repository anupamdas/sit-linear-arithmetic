import SIT.Logic

namespace SIT.Logic

variable {F : Type}

/-- Single-line judgments in the fragment used to translate atomic predicates. -/
inductive Derives (L : Logic F) : F → Prop where
  | k (A B) : Derives L (L.imp A (L.imp B A))
  | s (A B C) : Derives L (L.imp (L.imp A (L.imp B C))
      (L.imp (L.imp A B) (L.imp A C)))
  | mp {A B} : Derives L (L.imp A B) → Derives L A → Derives L B
  | gen (x : Nat) {A} : Derives L A → Derives L (L.all x A)
  | dist (x A B) : Derives L (L.imp (L.all x (L.imp A B)) (L.imp (L.all x A) (L.all x B)))
  | t (x A) : Derives L (L.imp (L.all x A) A)
  | four (x A) : Derives L (L.imp (L.all x A) (L.all x (L.all x A)))
  | comm (x y A) : Derives L (L.imp (L.all x (L.all y A)) (L.all y (L.all x A)))
  | eqSymm (x y) : Derives L (L.imp (L.eq x y) (L.eq y x))
  | eqTrans (x y z) : Derives L (L.imp (L.eq x y) (L.imp (L.eq y z) (L.eq x z)))
  | eqVac {w x y} : w ≠ x → w ≠ y → Derives L (L.imp (L.eq x y) (L.all w (L.eq x y)))
  | ax12 (x y A) : Derives L (L.imp (L.eq x y)
      (L.imp (L.all y A) (L.all x (L.imp (L.eq x y) A))))
  | five (x A) : Derives L (L.imp (L.neg (L.all x A)) (L.all x (L.neg (L.all x A))))
  | cp (A B) : Derives L (L.imp (L.imp A B) (L.imp (L.neg B) (L.neg A)))
  | absurd (A B) : Derives L (L.imp (L.neg A) (L.imp A B))
  | casesImp (A B C) : Derives L (L.imp (L.imp (L.neg A) C)
      (L.imp (L.imp B C) (L.imp (L.imp A B) C)))

namespace Derives

variable {L : Logic F} {A B C D : F}

/-- Lift a theorem under an additional hypothesis. -/
theorem weaken (h : L.Derives A) (B : F) : L.Derives (L.imp B A) :=
  (k A B).mp h

theorem ident (L : Logic F) (A : F) : L.Derives (L.imp A A) :=
  ((s A (L.imp A A) A).mp (k A (L.imp A A))).mp (k A A)

/-- Modus ponens under a common hypothesis. -/
theorem under (h : L.Derives (L.imp A (L.imp B C))) (p : L.Derives (L.imp A B)) :
    L.Derives (L.imp A C) :=
  ((s A B C).mp h).mp p

theorem chain (h : L.Derives (L.imp A B)) (g : L.Derives (L.imp B C)) :
    L.Derives (L.imp A C) :=
  (g.weaken A).under h

/-- Exchange the two antecedents. -/
theorem swap (h : L.Derives (L.imp A (L.imp B C))) :
    L.Derives (L.imp B (L.imp A C)) :=
  (k B A).chain ((s A B C).mp h)

/-- Contravariant action on the antecedent of an implication. -/
theorem pre (h : L.Derives (L.imp A B)) (C : F) :
    L.Derives (L.imp (L.imp B C) (L.imp A C)) :=
  ((k (L.imp B C) A).chain (s A B C)).under (h.weaken _)

/-- Composition as a theorem, for use under an additional guard. -/
theorem compose (L : Logic F) (A B C : F) :
    L.Derives (L.imp (L.imp A B) (L.imp (L.imp B C) (L.imp A C))) :=
  ((k (L.imp B C) A).chain (s A B C)).swap

theorem post (h : L.Derives (L.imp B C)) (A : F) :
    L.Derives (L.imp (L.imp A B) (L.imp A C)) :=
  (s A B C).mp (h.weaken A)

theorem guard (h : L.Derives (L.imp A (L.imp B C))) (p : L.Derives (L.imp D B)) :
    L.Derives (L.imp A (L.imp D C)) :=
  h.chain (p.pre C)

theorem allMono (h : L.Derives (L.imp A B)) (x : Nat) :
    L.Derives (L.imp (L.all x A) (L.all x B)) :=
  (dist x A B).mp (gen x h)

theorem contra (h : L.Derives (L.imp A B)) :
    L.Derives (L.imp (L.neg B) (L.neg A)) :=
  (cp A B).mp h

end Derives

open Derives

variable {L : Logic F} {x y w v : Nat} {A B : F}

/-- Vacuity of a quantifier is a derivability statement rather than a
    syntactic side condition on the translated formula. -/
abbrev Vac (L : Logic F) (x : Nat) (A : F) : Prop :=
  L.Derives (L.imp A (L.all x A))

theorem vac_neg (h : L.Vac x A) : L.Vac x (L.neg A) :=
  ((t x A).contra.chain (five x A)).chain (h.contra.allMono x)

theorem vac_imp (ha : L.Vac x A) (hb : L.Vac x B) : L.Vac x (L.imp A B) :=
  ((casesImp A B (L.all x (L.imp A B))).mp
    ((vac_neg ha).chain ((Derives.absurd A B).allMono x))).mp
    (hb.chain ((k B A).allMono x))

theorem vac_all (h : L.Vac x A) (y : Nat) : L.Vac x (L.all y A) :=
  (h.allMono y).chain (comm y x A)

/-- Every binder in the prefix has a vacuity proof, even if repeated. -/
theorem prefix_vac (L : Logic F) (W : List Nat) (A : F) (h : w ∈ W) :
    L.Vac w (L.prefix W A) := by
  induction W with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact four w (L.prefix xs A)
    | tail _ h => exact vac_all (ih h) x

theorem atVar_vac (hwt : w ≠ x) (h : L.Vac w A) :
    L.Vac w (L.atVar v A x) := by
  unfold atVar
  split
  · exact h
  · by_cases hwv : w = v
    · subst w
      exact four v _
    · exact vac_all (vac_imp (eqVac hwv hwt) h) v

/-- Translation of the fresh-variable axiom for a unary predicate. -/
theorem slot_vac (L : Logic F) (W : List Nat) (v : Nat) (A : F) (x : Nat)
    (hwt : w ≠ x) (hw : w = v ∨ w ∈ W) :
    L.Vac w (L.slot W v A x) := by
  rcases hw with rfl | hw
  · simp only [slot, atVar, if_neg (Ne.symm hwt)]
    exact four _ _
  · exact atVar_vac hwt (L.prefix_vac W A hw)

/-- Removing a prefix uses just the T instances for its binders. -/
theorem prefix_elim (L : Logic F) (W : List Nat) (A : F) :
    L.Derives (L.imp (L.prefix W A) A) := by
  induction W with
  | nil => exact ident L A
  | cons x xs ih => exact (t x (L.prefix xs A)).chain ih

/-- A prefixed schema body follows from the body once its outer
    skeleton has been checked for vacuity at each of the binders. -/
theorem prefix_intro (L : Logic F) (W : List Nat) (A : F)
    (h : ∀ w ∈ W, L.Vac w A) : L.Derives (L.imp A (L.prefix W A)) := by
  induction W with
  | nil => exact ident L A
  | cons x xs ih =>
    have hs : ∀ w ∈ xs, L.Vac w A := fun w hw => h w (List.mem_cons_of_mem _ hw)
    exact (h x (List.mem_cons_self ..)).chain ((ih hs).allMono x)

/-- Monotonicity of the guarded argument translation. -/
theorem atVar_mono (h : L.Derives (L.imp A B)) (v x : Nat) :
    L.Derives (L.imp (L.atVar v A x) (L.atVar v B x)) := by
  unfold atVar
  split
  · exact h
  · exact (h.post (L.eq v x)).allMono v

/-- When the antecedent of the equality is the distinguished variable,
    axiom 12 transports the whole prefix at once. -/
theorem guarded_forward (h : L.Vac y A) (v : Nat) :
    L.Derives (L.imp (L.eq v y) (L.imp A (L.all v (L.imp (L.eq v y) A)))) :=
  (ax12 v y A).guard h

theorem guarded_reverse (L : Logic F) (v x : Nat) (A : F) :
    L.Derives (L.imp (L.eq x v) (L.imp (L.all v (L.imp (L.eq v x) A)) A)) :=
  (eqSymm x v).chain (t v (L.imp (L.eq v x) A)).swap

/-- Both arguments use equality guards. Only atomic equality needs a
    direct occurrence check. -/
theorem guarded_congr (L : Logic F) (v x y : Nat) (A : F)
    (hx : x ≠ v) (hy : y ≠ v) :
    L.Derives (L.imp (L.eq x y)
      (L.imp (L.all v (L.imp (L.eq v x) A)) (L.all v (L.imp (L.eq v y) A)))) := by
  have he : L.Derives (L.imp (L.eq x y) (L.imp (L.eq v y) (L.eq v x))) :=
    (eqSymm x y).chain (eqTrans v y x).swap
  have hg := he.chain (compose L (L.eq v y) (L.eq v x) A)
  exact ((eqVac (Ne.symm hx) (Ne.symm hy)).chain (hg.allMono v)).chain
    (dist v (L.imp (L.eq v x) A) (L.imp (L.eq v y) A))

/-- Transport at any two variables. The only use of a vacuity
    hypothesis is when the source argument is the distinguished one. -/
theorem atVar_congr (L : Logic F) (v x y : Nat) (A : F)
    (h : x = v → y ≠ v → L.Vac y A) :
    L.Derives (L.imp (L.eq x y) (L.imp (L.atVar v A x) (L.atVar v A y))) := by
  unfold atVar
  by_cases hx : x = v
  · subst x
    rw [if_pos rfl]
    by_cases hy : y = v
    · rw [if_pos hy]
      exact (ident L A).weaken _
    · rw [if_neg hy]
      exact guarded_forward (h rfl hy) v
  · rw [if_neg hx]
    by_cases hy : y = v
    · subst y
      rw [if_pos rfl]
      exact L.guarded_reverse v x A
    · rw [if_neg hy]
      exact L.guarded_congr v x y A hx hy

/-- Translation of equality congruence for a unary predicate. -/
theorem slot_congr (L : Logic F) (W : List Nat) (v : Nat) (A : F)
    (x y : Nat) (hy : y = v ∨ y ∈ W) :
    L.Derives (L.imp (L.eq x y) (L.imp (L.slot W v A x) (L.slot W v A y))) :=
  L.atVar_congr v x y (L.prefix W A)
    (fun _ h => L.prefix_vac W A (hy.resolve_left h))

end SIT.Logic
