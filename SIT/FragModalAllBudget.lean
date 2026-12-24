import SIT.FragModalAll

/-! # One cost and one vacuous prefix for ordinary universal binder certificates -/
namespace SIT.FragPositive.Quantifier
open FragNode FragNode.Names FragName.Templates FragCheck
open FragCalc.Stable (Rate)
noncomputable section

variable {i : Nat}
def RateFor (hi : 1 ≤ i) (W : List Nat) (E : Nat) :=
  ∃ C J : Nat, Certificates (hp hi) i hi W C ∧ GuardBridge.Test hi FragU.cleanLength W 1 J ∧
    ∀ (k : Mode) (z : Bool), Rate (hp hi) (Pass.cost W + Names.cost W) (C+J) E
      (assumptions k z W) (output k W)

private theorem raise {hi : 1 ≤ i} {W : List Nat} {k : Mode} {z : Bool} {C D E K : Nat}
    (h : Rate (hp hi) C D E (assumptions k z W) (output k W)) (le : E ≤ K) :
    Rate (hp hi) C D K (assumptions k z W) (output k W) := by
  intro m g c q a f hq hf hc hs facts
  exact (h c hq hf hc hs facts).raise le

private theorem rates (hi : 1 ≤ i) (rs : List (Mode × Bool)) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∀ C D, ∃ E, ∀ r ∈ rs, Rate (hp hi) C D E (assumptions r.1 r.2 W) (output r.1 W) := by
  induction rs with
  | nil => exact ⟨[],fun _ _ _ _ _ => ⟨0,by simp⟩⟩
  | cons r rs ih =>
    obtain ⟨u,h⟩ := stable hi r.1 r.2
    obtain ⟨v,g⟩ := ih
    refine ⟨u ++ v,?_⟩
    intro W hw cov C D
    obtain ⟨n,hn⟩ := ((h W hw (fun j p => cov j (List.mem_append_left _ p))).fits (hp hi)).emit C D
    obtain ⟨l,hl⟩ := g W hw (fun j p => cov j (List.mem_append_right _ p)) C D
    refine ⟨max n l,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|p
    · exact raise (hi := hi) hn (Nat.le_max_left ..)
    · exact raise (hi := hi) (hl _ p) (Nat.le_max_right ..)

theorem budget (hi : 1 ≤ i) :
    ∃ xs : List Nat, ∀ W : List Nat, 0 ∉ W → (∀ j ∈ xs, j ≠ 0 → j ∈ W) →
      ∃ E, RateFor hi W E := by
  obtain ⟨xs,h⟩ := GuardBridge.distinguished hi FragU.cleanLength
  let rs : List (Mode × Bool) := [(.form,true),(.form,false),(.well,true),(.well,false),
    (.absent,true),(.absent,false)]
  obtain ⟨ys,p⟩ := rates hi rs
  refine ⟨xs++ys,?_⟩
  intro W hw cov
  obtain ⟨C,_,_,J,c,_,_,j⟩ := h W hw (fun j hj => cov j (List.mem_append_left _ hj))
  obtain ⟨E,e⟩ := p W hw (fun j hj => cov j (List.mem_append_right _ hj))
    (Pass.cost W + Names.cost W) (C+J)
  refine ⟨E,C,J,c,j,?_⟩
  intro k z
  exact e (k,z) (by cases k <;> cases z <;> simp [rs])

end
end SIT.FragPositive.Quantifier
