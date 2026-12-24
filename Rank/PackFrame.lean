import Rank.Frames

/-!
# Realizing a fixed context by binary numeral slots
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout}


open Frame

theorem Frame.place (k : ℕ) {x : Γ.Args m} (a : Γ.within s x) :
    ∃ ρ : Val m.X, Inside s ρ ∧ ∀ d : Outside, ∀ (τ : m.X → Y d) (σ : Val d.D),
      (∀ i, i<count Γ → σ (k+i)=τ (ρ i)) → read k Γ d σ = Γ.map τ x := by
  induction Γ generalizing k with
  | tape =>
    exact ⟨fun _ => x,fun _ => a,fun _ _ _ b => b 0 (by simp [count])⟩
  | index =>
    exact ⟨fun _ => x,fun _ => Tiny.fits a,fun _ _ _ b => b 0 (by simp [count])⟩
  | pair l r u v =>
    obtain ⟨ρ,p,g⟩ := u k a.1
    obtain ⟨δ,q,w⟩ := v (k+count l) a.2
    refine ⟨fun i => if i<count l then ρ i else δ (i-count l),?_,?_⟩
    · intro i
      dsimp
      split
      · exact p _
      exact q _
    intro d τ σ b
    simp only [count] at b
    refine Prod.ext (g d τ σ ?_) (w d τ σ ?_)
    · intro i h
      simpa only [if_pos h] using b i (by omega)
    intro i h
    have t := b (count l+i) (by omega)
    simpa only [if_neg (Nat.not_lt.mpr (Nat.le_add_right ..)),Nat.add_sub_cancel_left,add_assoc]
      using t

abbrev Sample := ∀ d : Outside, Val d.D → Prop
def FormulaFor (P : Sample) :=
  ∃ A : Fm, A.WF ∧ ∀ (d : Outside) (σ : Val d.D), d.M.sat σ A ↔ P d σ
abbrev Condition (Γ : Frame) := ∀ m : Engine, Γ.Args m → Prop
abbrev Expression (Γ : Frame) := ∀ m : Engine, Γ.Args m → m.X

def Reads (Γ : Frame) (P : Condition Γ) :=
  ∀ {k} {e : Γ.Layout}, Γ.placed k e →
    FormulaFor fun d σ => P (outer d) (e d σ)

theorem Reads.visible [Engine.Wide m] {P : Condition (.pair Γ .index)}
    (p : Reads _ P) {x : Γ.Args m} (a : Γ.within s x) :
    Visible s (fun d τ y => P (outer d) (Γ.map τ x,y)) := by
  have b : placed (5+count Γ) (.pair Γ .index) (fun d σ => (read 5 Γ d σ,σ 0)) :=
    ⟨fits Γ 5 _ le_rfl,0,by omega,fun _ _ => rfl⟩
  obtain ⟨A,w,z⟩ := p b
  obtain ⟨ρ,c,g⟩ := place 5 a
  apply (Display.freeze_in c (count Γ) (Display.basic w)).congr
  intro i _ d τ σ
  apply (z d _).trans
  have l := g d τ (freeze (τ ∘ ρ) (count Γ) σ) (by
    intro j u
    simp [freeze,show 5+j<count Γ+5 by omega])
  simp only [l,show freeze (τ ∘ ρ) (count Γ) σ 0 = σ 0 by simp [freeze]]


end
end Rank.Gap.Check

