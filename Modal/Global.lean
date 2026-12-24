import Modal.Fragments
/-! # One arithmetic model for a whole complete modal theory -/
namespace SIT.Modal
open Blocks SIT.Semantics
noncomputable section

inductive Request (w : World) : Fm → Prop
  | ind {b} : PindAx b → Request w b
  | mark (i) : Request w (delta i)
  | pos (a) : w.has a → Request w (star a)
  | neg (a) : ¬w.has a → Request w (.neg (star a))

variable {w : World}

theorem finite_depth {l : List Fm} (q : Compact.Part (Request w) l) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ {Z : Type} (M : Str Z), AtDepth w k M → M.Models l := by
  induction l with
  | nil => exact ⟨0,fun _ _ {_} _ _ _ h => by contradiction⟩
  | cons b l ih =>
    obtain ⟨n,t⟩ := ih (fun _ h => q _ (List.mem_cons_of_mem _ h))
    have single : ∃ m : ℕ, ∀ k ≥ m, ∀ {Z : Type} (M : Str Z), AtDepth w k M → M.Valid b := by
      cases q b List.mem_cons_self with
      | ind h => exact ⟨0,fun _ _ {_} _ u => u.model.instances _ h⟩
      | mark i => exact ⟨0,fun _ _ {_} _ u => u.markers i⟩
      | pos a h => exact ⟨depth a,fun _ d {_} _ u σ => (u.truth a d σ).mpr h⟩
      | neg a h => exact ⟨depth a,fun _ d {_} _ u σ v => h ((u.truth a d σ).mp v)⟩
    obtain ⟨m,r⟩ := single
    refine ⟨max m n,fun k e {_} M u a h => ?_⟩
    rcases List.mem_cons.mp h with rfl|v
    · exact r k (le_trans (le_max_left _ _) e) M u
    · exact t k (le_trans (le_max_right _ _) e) M u a v

theorem global_realisation (w : World) :
    ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), RelModels M ∧ (∀ i, M.Valid (delta i)) ∧
      ∀ a σ, M.sat σ (star a) ↔ w.has a := by
  have wf : ∀ a, Request w a → a.WF := by
    rintro a p
    cases p with
    | ind h => exact h.wf
    | mark i => exact B_wf _ _
    | pos b _ | neg b _ => exact (arithmetic witness_sentences b).1
  have fin : ∀ l, Compact.Part (Request w) l →
      ∃ (Z : Type) (_ : Nonempty Z) (M : Str Z), M.Models (l ++ base) ∧
        FragCalc.Induction noInd M := by
    intro l b
    obtain ⟨n,h⟩ := finite_depth b
    obtain ⟨Z,q,M,t⟩ := realise n w
    refine ⟨Z,q,M,?_,fun _ e => by contradiction⟩
    intro a u
    exact (List.mem_append.mp u).elim (h n le_rfl M t a) (t.model.fixed a)
  obtain ⟨Z,q,M,m,_,r⟩ := Compact.compactness base_good wf fin
  refine ⟨Z,q,M,⟨m,fun _ h => r _ (.ind h)⟩,fun i => r _ (.mark i),?_⟩
  exact fun a σ => ⟨fun h => Classical.byContradiction fun g => r _ (.neg a g) σ h,
    fun h => r _ (.pos a h) σ⟩

end
end SIT.Modal
