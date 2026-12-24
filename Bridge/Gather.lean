import Bridge.DataRaw
import Bridge.AxiomFill
import Bridge.Label

/-! # Finite families of sharp choices without an array code

We only enumerate the fixed list of letters of a standard diagram. Each
letter is bound using its own sharp quantifier or word reader. Repeated
indices are harmless. Outside the list, every value is the given default.
-/
namespace SIT.Sharp.Recast
variable [View]
open FragDef
noncomputable section
variable {m : World} {Γ : Ctx m.D} {I : Type}

def Gather (xs : List I) (R : I → m.R.Word → Prop) (a : m.R.Word)
    (f : I → m.R.Word) :=
  (∀ i ∈ xs, R i (f i)) ∧ (∀ i, i ∉ xs → f i = a)

omit [View] in
theorem gather {D : ∀ Δ : Ctx m.D, WFn m.h Δ → Prop}
    (lift : ∀ {Δ Θ : Ctx m.D} {r : Θ.X → Δ.X} {v : WFn m.h Δ},
      D Δ v → Ext Θ Δ r → D Θ (fun y => v (r y)))
    (xs : List I) {a : WFn m.h Γ} (ha : D Γ a)
    {R : Γ.X → I → m.R.Word → Prop}
    (rd : ∀ i ∈ xs, ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {P : Δ.X → m.R.Word → Prop},
      (∀ {Θ : Ctx m.D} {s : Θ.X → Δ.X}, Ext Θ Δ s → ∀ {w : WFn m.h Θ},
        D Θ w → Pred m.O Θ (fun y => P (s y) (w y))) →
      Pred m.O Δ (fun y => ∃ w, R (r y) i w ∧ P y w))
    {Q : Γ.X → (I → m.R.Word) → Prop}
    (k : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {f : Δ.X → I → m.R.Word}, (∀ i, D Δ (fun y => f y i)) →
      Pred m.O Δ (fun y => Q (r y) (f y))) :
    Pred m.O Γ (fun y => ∃ f, Gather xs (R y) (a y) f ∧ Q y f) := by
  classical
  have idE (Δ : Ctx m.D) : Ext Δ Δ id := ⟨Nat.le_refl _,fun h => h⟩
  induction xs generalizing Γ with
  | nil =>
    refine (k (idE Γ) (f := fun y _ => a y) (fun _ => ha)).congr ?_
    intro y
    constructor
    · exact fun h => ⟨_,⟨by simp,fun _ _ => rfl⟩,h⟩
    · rintro ⟨f,⟨_,e⟩,h⟩
      rwa [show f = fun _ => a y from funext fun i => e i (by simp)] at h
  | cons i xs ih =>
    refine (rd i (List.mem_cons_self ..) (idE Γ) (P := fun y w =>
      ∃ f, Gather xs (R y) (a y) f ∧ Q y (fun j => if j=i then w else f j)) ?_).congr ?_
    · intro Δ r e w hw
      apply ih (lift ha e) (R := fun y => R (r y))
        (fun j hj {_ _} d => rd j (List.mem_cons_of_mem _ hj) (e.comp d))
        (Q := fun y f => Q (r y) (fun j => if j=i then w y else f j))
      intro Θ s d f hf
      apply k (e.comp d) (f := fun y j => if j=i then w (s y) else f y j)
      intro j
      by_cases h : j=i
      · simp only [if_pos h]
        exact lift hw d
      · simp only [if_neg h]
        exact hf j
    · intro y
      constructor
      · rintro ⟨w,h,f,⟨u,v⟩,t⟩
        refine ⟨_,⟨?_,?_⟩,t⟩
        · intro j hj
          by_cases e : j=i
          · subst j
            simpa only [if_true] using h
          · rw [if_neg e]
            exact u j ((List.mem_cons.mp hj).resolve_left e)
        · intro j hj
          simp only [List.mem_cons,not_or] at hj
          rw [if_neg hj.1,v j hj.2]
      · rintro ⟨f,⟨u,v⟩,t⟩
        let g := fun j => if j ∈ xs then f j else a y
        refine ⟨f i,u _ (List.mem_cons_self ..),g,⟨?_,?_⟩,?_⟩
        · intro j hj
          simp only [g,if_pos hj]
          exact u _ (List.mem_cons_of_mem _ hj)
        · intro j hj
          simp only [g,if_neg hj]
        · have eq : (fun j => if j=i then f i else g j) = f := by
            funext j
            by_cases e : j=i
            · simp [e]
            rw [if_neg e]
            by_cases z : j ∈ xs
            · simp [g,z]
            · simp only [g,if_neg z,v j (by simp [e,z])]
          rwa [eq]

omit [View] in
theorem test_all (xs : List I) {P : Γ.X → I → Prop}
    (h : ∀ i ∈ xs, Pred m.O Γ (fun y => P y i)) :
    Pred m.O Γ (fun y => ∀ i ∈ xs, P y i) := by
  induction xs with
  | nil => exact ((WordDef.empty m Γ).eq (WordDef.empty m Γ)).congr (fun _ => by simp)
  | cons i xs ih =>
    exact ((h i (List.mem_cons_self ..)).and
      (ih (fun _ hj => h _ (List.mem_cons_of_mem _ hj)))).congr (fun _ => by simp)
end
end SIT.Sharp.Recast
