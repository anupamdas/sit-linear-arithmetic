import SIT.FragGBindBlocks

/-! # A uniform block for the implication immediately inside the guard binder -/
namespace SIT.FragNode.GBind
open FragScan FragBuss FragPositive Names
open Equation (eq2)
noncomputable section
variable {i : Nat}

private def Tail (hi : 1 ≤ i) (W : List Nat) (E : Nat) (u : Tree) :=
  ∀ {D : Type} {R : Ops D} {H : R.Models i} {t a q : H.ring.Word}
    {ρ : Nat → H.ring.Word} {z f : P → H.ring.Word},
    Read (m := words H hi) W t ρ a u z →
    let b := (words H hi).R.word [.all] ⋄ ρ 0 ⋄ (words H hi).R.word [.imp] ⋄ u.eval ρ ⋄ a
    Apply H hi W f z b → Block H hi W f q b E (eq2 .imp tailKey (key u) body)

def TailCost (hi : 1 ≤ i) (W : List Nat) (E : Nat) :=
  ∀ u ∈ patterns, Tail hi W E u

private theorem single (hi : 1 ≤ i) (W : List Nat) (u : Tree) :
    ∃ E, Tail hi W E u := by
  obtain ⟨E,p⟩ := Equation.available2 (hp hi) W .imp rfl tailKey (key u) body (Pass.cost W)
  refine ⟨E,?_⟩
  intro D R H t a q ρ z f rd _ ap
  have e := rd.tailEq
  rw [← ap.eq,← ap.eq,← ap.eq] at e
  exact p (FragCheck.GuardBridge.closed H hi FragU.cleanLength (length_meaning H hi))
    ap.form ap.clean ap.cost e

theorem tail_cost (hi : 1 ≤ i) (W : List Nat) : ∃ E, TailCost hi W E := by
  have lib (l : List Tree) : ∃ E, ∀ u ∈ l, Tail hi W E u := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons u us ih =>
      obtain ⟨C,h⟩ := single hi W u
      obtain ⟨E,f⟩ := ih
      refine ⟨C+E,?_⟩
      intro v hv D R H t a q ρ z g rd _ ap
      rcases List.mem_cons.mp hv with rfl|p
      · exact (h rd ap).raise (Nat.le_add_right _ _)
      · exact (f v p rd ap).raise (Nat.le_add_left _ _)
  exact lib patterns

end
end SIT.FragNode.GBind
