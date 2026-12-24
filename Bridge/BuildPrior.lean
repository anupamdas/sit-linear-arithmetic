import Bridge.Lookup

/-! # Causality of the literal description rule -/
namespace SIT.Sharp.Recast.Build
open FragDef FragLengthGraph Slots Words Grammar
open FragNode (Layout)
noncomputable section
variable {m : World} {L : Layout} {N T U : Map m} {x y : m.R.Word}
  {b : Tok} {bs : List Bool} {a : m.D}

private theorem change_parts
    (same : ∀ x y, m.R.LT (m.h.size x) a → T x y → U x y)
    (small : m.R.LT (m.h.size x) a) (h : parts L N T b bs x y) :
    parts L N U b bs x y := by
  induction bs generalizing x y with
  | nil => exact h
  | cons j js ih =>
    obtain ⟨v,r,rfl,z,s,rfl,inp,rest⟩ := h
    rw [size_cat] at small
    refine ⟨v,r,rfl,z,s,rfl,?_,ih (m.R.lt_of_le_of_lt (m.R.le_add_left ..) small) rest⟩
    cases j
    · exact inp
    · exact ⟨inp.1,same v z (m.R.lt_of_le_of_lt (m.R.le_add_right ..) small) inp.2⟩

private theorem change_body {M : m.R.Word → Prop}
    (same : ∀ B E, m.R.LT (m.h.size B) (m.h.size x) → T B E → U B E)
    (h : body L N T M x y) : body L N U M x y := by
  rcases h with ⟨marked,b,hb,u,v,rfl,rfl,parts⟩|h
  · refine Or.inl ⟨marked,b,hb,u,v,rfl,rfl,change_parts same ?_ parts⟩
    rw [size_cat,size_token,m.R.add_comm]
    exact (m.R.lt_iff ..).mpr (m.R.refl _)
  · exact Or.inr h

theorem prior {p : m.R.Word} {d : Nat} {z t : m.D}
    (L : Layout) (N : Map m) (Z c : m.D) (tape : Tape p d z t) :
    Queue.BuildPrior m z (m.R.emb 16) (cells p d) (lengths m (slots p d))
      (letters m (slots p d)) (scan m (cells p d) t z) Z (m.R.emb 16) c
      (make L N p d z t Z c) := by
  intro i a s q slot w v same E
  constructor
  · rintro ⟨B,key,eq,h⟩
    exact ⟨B,key,eq,change_body (fun _ _ lt =>
      Lookup.transfer tape slot same (eq ▸ lt)) h⟩
  · rintro ⟨B,key,eq,h⟩
    exact ⟨B,key,eq,change_body (fun _ _ lt =>
      Lookup.transfer tape slot (fun k e u => (same k e u).symm) (eq ▸ lt)) h⟩

end
end SIT.Sharp.Recast.Build
