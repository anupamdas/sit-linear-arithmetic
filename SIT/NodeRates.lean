import SIT.NodeFinish
import SIT.NodeRate

/-! One common prefix and one common rate for all parent certificates. -/
namespace SIT.NodeCert
open Words NodeLayout
open Scan.Grammar (formTags)

private def rateFor (W : List Nat) (C D E : Nat) (s : Mode) (d : Tok) :=
  Stable.Rate C D E (translated W s d) (result W s d)

private theorem larger {W : List Nat} {C D E F : Nat} {s : Mode} {d : Tok}
    (h : rateFor W C D E s d) (e : E ≤ F) : rateFor W C D F s d := by
  intro m q a f g hf hs facts
  exact (h g hf hs facts).raise e

private theorem one (s : Mode) (d : Tok) :
    Ready (fun W => ∀ C D, ∃ E, Allowed s d → rateFor W C D E s d) := by
  by_cases h : Allowed s d
  · obtain ⟨xs,r⟩ := parent_rate h
    refine ⟨xs,?_⟩
    intro W hw hc C D
    obtain ⟨E,e⟩ := r W hw hc C D
    exact ⟨E,fun _ => e⟩
  · exact ⟨[],fun _ _ _ _ _ => ⟨0,fun e => (h e).elim⟩⟩

private theorem someRates (L : List (Mode × Tok)) :
    Ready (fun W => ∀ C D, ∃ E, ∀ s d, (s,d) ∈ L → Allowed s d → rateFor W C D E s d) := by
  induction L with
  | nil => exact ⟨[],fun _ _ _ _ _ => ⟨0,by simp⟩⟩
  | cons x _ ih =>
    obtain ⟨s,d⟩ := x
    obtain ⟨xs,r⟩ := (one s d).and ih
    refine ⟨xs,?_⟩
    intro W hw hc C D
    obtain ⟨h,g⟩ := r W hw hc
    obtain ⟨E,head⟩ := h C D
    obtain ⟨F,tail⟩ := g C D
    refine ⟨max E F,?_⟩
    intro u a h ha
    rcases List.mem_cons.mp h with eq|h
    · cases eq
      exact larger (head ha) (Nat.le_max_left _ _)
    · exact larger (tail u a h ha) (Nat.le_max_right _ _)

theorem rates : Ready (fun W => ∀ C D, ∃ E, ∀ s d, Allowed s d →
    Stable.Rate C D E (translated W s d) (result W s d)) := by
  let modes : List Mode := [.plain,.bounded,.absent]
  obtain ⟨xs,r⟩ := someRates (modes.flatMap fun s => formTags.map (s,·))
  refine ⟨xs,?_⟩
  intro W hw hc C D
  obtain ⟨E,e⟩ := r W hw hc C D
  refine ⟨E,?_⟩
  intro s d h
  exact e s d (List.mem_flatMap.mpr ⟨s,by cases s <;> simp [modes],
    List.mem_map.mpr ⟨d,h.1,rfl⟩⟩) h

end SIT.NodeCert
