import Rank.Projection

/-!
# Displaying a compiled bounded statement with a free index
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {A B : Form m.X} {ρ : Val m.X} {α : Formula} {c : Term} {l : ℕ}


open Blocks.Local Sharp.Recast

def Inside (s : m.X) (ρ : Val m.X) := ∀ j, Fits s (ρ j)
omit [Engine.Wide m] in
theorem Inside.update (a : Inside s ρ) (f : Fits s x) (l : ℕ) :
    Inside s (set ρ l x) := by
  intro i
  by_cases e : i=l
  · subst i; rw [set_self]; exact f
  rw [set_other e]
  exact a i

theorem compiled (a : Inside s ρ) (b : α.bounded=true) (l : ℕ) :
    Visible s (fun d τ x => d.O.sat (set (τ ∘ ρ) l x) α) := by
  let E (i : ℕ) := if i=l then 0 else if i < arity α then i+5 else 5
  have k : FragPresentation.Below (arity α+6) E := by
    refine ⟨by omega,?_⟩
    intro i
    unfold E FragPresentation.active
    split_ifs <;> constructor <;> omega
  obtain ⟨f,_,w,_,v⟩ := Blocks.Compiler.compile FragU.cleanLength (fun m => m.hl) α b k
  apply (Display.freeze_in a (arity α) (Display.basic w)).congr
  intro i _ d τ σ
  apply (v d.toWorld _).trans
  apply sat_project
  intro j hj
  by_cases e : j=l
  · subst j; simp [E,freeze]
  simp [E,e,freeze,hj,set_other e]

theorem only_bounded (h : Blocks.OnlyLengths α) : α.bounded = true :=
  (Blocks.Scheme.mk 0 α h).bounded

theorem Inside.eval (h : Large s) (a : Inside s ρ) (c : Term) :
    Fits s (m.R.eval ρ c) := by
  induction c with
  | var i => exact a i
  | zero => exact (tiny_zero _).fits
  | one => exact (tiny_one h).fits
  | succ _ ih => exact ih.next h
  | len _ ih => exact ih.mono (lle_self _)
  | half _ ih => exact ih.mono (hle _)
  | add _ _ u v => exact u.add v h
  | mul _ _ u v => exact u.mul v
  | msp _ _ u _ => exact u.mono (Blocks.Weak.msp_le m.basic ..)


end
end Rank.Gap

