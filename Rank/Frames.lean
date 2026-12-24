import Rank.ParserFacts

/-!
# Variable contexts for the arithmetic certification lemmas
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ}


/-- A list of variables, with arbitrary product grouping. A short slot
can be used for interval enumeration, a long slot can hold a bit tape. -/
inductive Frame where
  | tape
  | index
  | pair (l r : Frame)

namespace Frame

abbrev Args : Frame → Engine → Type
  | .tape,m | .index,m => m.X
  | .pair l r,m => Args l m × Args r m

def within (s : m.X) : ∀ Γ : Frame, Γ.Args m → Prop
  | .tape,x => Fits s x
  | .index,x => Tiny s x
  | .pair l r,x => within s l x.1 ∧ within s r x.2

def map {m n : Engine} (f : m.X → n.X) : ∀ Γ : Frame, Γ.Args m → Γ.Args n
  | .tape,x | .index,x => f x
  | .pair l r,x => (map f l x.1,map f r x.2)

abbrev Layout (Γ : Frame) := ∀ d : Outside, Val d.D → Γ.Args (outer d)
def placed (k : ℕ) : ∀ Γ : Frame, Γ.Layout → Prop
  | .tape,e | .index,e => ∃ j, j < k ∧ ∀ d σ, e d σ=σ j
  | .pair l r,e => placed k l (fun d σ => (e d σ).1) ∧ placed k r (fun d σ => (e d σ).2)

variable {Γ Δ : Frame} {e : Layout Γ}

theorem later (a : placed k Γ e) (b : k ≤ j) : placed j Γ e := by
  induction Γ with
  | tape | index =>
    obtain ⟨i,l,v⟩ := a
    exact ⟨i,l.trans_le b,v⟩
  | pair _ _ u v => exact ⟨u a.1,v a.2⟩

theorem fixed (a : placed k Γ e) (b : k ≤ j) (d : Outside) (σ : Val d.D) (x : d.D) :
    e d (set σ j x) = e d σ := by
  induction Γ with
  | tape | index =>
    obtain ⟨i,l,u⟩ := a
    exact (u ..).trans ((set_other (l.trans_le b).ne ..).trans (u ..).symm)
  | pair _ _ u v => exact Prod.ext (u a.1) (v a.2)

def count : Frame → ℕ
  | .tape | .index => 1
  | .pair l r => count l + count r

def read (i : ℕ) : ∀ Γ, Layout Γ
  | .tape,_,σ | .index,_,σ => σ i
  | .pair l r,d,σ => (read i l d σ,read (i+count l) r d σ)
termination_by structural Γ => Γ

theorem fits (Γ : Frame) (i k : ℕ) (b : i+count Γ ≤ k) : placed k Γ (read i Γ) := by
  induction Γ generalizing i with
  | tape | index =>
    simp only [count] at b
    exact ⟨i,b,fun _ _ => rfl⟩
  | pair l r u v =>
    simp only [count] at b
    exact ⟨u _ (by omega),v _ (by omega)⟩

end Frame


end
end Rank.Gap.Check

