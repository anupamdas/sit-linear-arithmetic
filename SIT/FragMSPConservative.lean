import SIT.FragMSPElim
import SIT.FragMonotone
import SIT.FragPresentation

/-!
# Unique expansion of every positive model

Elimination precedes the use of induction. In particular it does not
assume that the underlying basic structure already satisfies induction
for formulas involving MSP. The resulting old formula is uniform in
the structure and the assignment and needs no change of free variables.
-/
namespace SIT.FragBuss
open Semantics FragPresentation
variable {i : Nat} {a : Formula} {D : Type} {R : Ops D}

namespace Elim
theorem sigma (hi : 1 ≤ i) (ha : a.test i = true) :
    ∃ b : Formula, b.plain = true ∧ b.test i = true ∧
      ∀ {X : Type} (S : Ops X), S.Basic → ∀ σ, S.sat σ b ↔ S.sat σ a := by
  obtain ⟨n,h⟩ := uniform_support a
  let ρ (x : Nat) := if x < n then x else 0
  have e : Scope (n+1) ρ := by
    intro x
    unfold ρ
    split <;> omega
  obtain ⟨ba,ra⟩ := Formula.test_iff.mp ha
  obtain ⟨b,p,t,g⟩ := (compile a ba).1 i hi ra e
  refine ⟨b,p,t,?_⟩
  intro X S basic σ
  exact (g ⟨X,S,basic⟩ σ).trans (h S _ _ (fun x hx => by simp [ρ,hx]))

theorem pi (hi : 1 ≤ i) (ha : a.piTest i = true) :
    ∃ b : Formula, b.plain = true ∧ b.piTest i = true ∧
      ∀ {X : Type} (S : Ops X), S.Basic → ∀ σ, S.sat σ b ↔ S.sat σ a := by
  obtain ⟨b,p,t,g⟩ := sigma hi (a := a.neg) ha
  refine ⟨b.neg,p,t,?_⟩
  intro X S basic σ
  simp [Ops.sat,g S basic]

end Elim

namespace Ops

theorem Basic.induction (h : R.Basic) (hi : 1 ≤ i) (ind : R.PlainInduction i) :
    R.Induction i := by
  intro a ha x σ start step y
  obtain ⟨b,p,t,g⟩ := Elim.sigma hi ha
  have e := g R h
  apply (e _).mp
  exact ind b p t x σ ((e _).mpr start) (fun z hz => (e _).mpr (step z ((e _).mp hz))) y

theorem PlainModel.expand (h : R.PlainModel i) (hi : 1 ≤ i) :
    ∃ f, (R.withMSP f).Models i := by
  obtain ⟨f,g⟩ := h.chooseMSP hi
  exact ⟨f,g,g.induction hi (h.change f).ind⟩

theorem PlainModel.unique_expansion (h : R.PlainModel i) (hi : 1 ≤ i) :
    ∃ f, (R.withMSP f).Models i ∧ ∀ g, (R.withMSP g).Models i → g = f := by
  obtain ⟨f,hf⟩ := h.expand hi
  refine ⟨f,hf,?_⟩
  intro g hg
  funext x y
  exact (hg.msp_iff x y (f x y)).mp ((hf.msp_iff x y _).mpr rfl)

theorem PlainRecursion.unique_expansion (h : R.PlainRecursion) (hi : 1 ≤ i)
    (ind : R.PlainInduction i) :
    ∃ f, (R.withMSP f).Models i ∧ ∀ g, (R.withMSP g).Models i → g = f :=
  (h.plainModel hi ind).unique_expansion hi

theorem conservative (hi : 1 ≤ i) (ha : a.plain = true) :
    (∀ {X : Type} (S : Ops X), S.Models i → ∀ σ, S.sat σ a) ↔
    (∀ {X : Type} (S : Ops X), S.PlainRecursion → S.PlainInduction i → ∀ σ, S.sat σ a) := by
  constructor
  · intro e X S h ind σ
    obtain ⟨f,g,_⟩ := h.unique_expansion hi ind
    exact (S.sat_plain f σ ha).mp (e _ g σ)
  · intro e X S H
    exact e S ((models_iff_recursion hi).mp H).1.toPlainRecursion H.plain.ind

end Ops
end SIT.FragBuss
