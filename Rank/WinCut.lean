import Rank.WinCompact
import Rank.WinScale

/-!
Each finite multiplicative logarithmic stage has a first-order membership
test. Binary iteration gives short proofs that the designated numeral
lies in any fixed stage, at the smaller logarithmic allowance.
-/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} [Engine.Wide m] {x y z n : m.X}

open Rank.Print Form


def unaryStage (i : ℕ) : UnaryTest := fun d x => (d.I i).mem x

theorem twoPlaces (j : ℕ) :
    Frame.placed (j+2) dual (fun _ σ => (σ j,σ (j+1))) :=
  ⟨⟨j,by omega,fun _ _ => rfl⟩,j+1,by omega,fun _ _ => rfl⟩

theorem stage_formula (i j : ℕ) : FormulaFor (fun d σ => unaryStage i d (σ j)) := by
  induction i generalizing j with
  | zero => exact ⟨Form.eq j j,trivial,fun _ _ => iff_of_true rfl trivial⟩
  | succ i ih =>
    have a (k : ℕ) : FormulaFor (fun d σ => (d.I i).hasLength (σ k)) := by
      have l := index.atSlots (here dual).left
      have r := index.atSlots (here dual).right
      have w := (l.toValue.le r.toValue.len.toValue).defines (twoPlaces k)
      apply (((ih (k+1)).conj w).ex (k+1)).congr
      intro d σ
      simp only [set_self,set_other (Nat.lt_succ_self k).ne]
      exact Iff.rfl
    have mul := (index.atSlots (here dual).left).mul (index.atSlots (here dual).right)
    have b := Produces.single (Γ := dual) (f := fun _ x => x.1*x.2) mul.toValue.graph (H := fun d x => (d.I i).hasLength x)
      (fun k _ => a k) (twoPlaces j)
    apply ((a j).conj (((a (j+1)).impl b).all (j+1))).congr
    intro d σ
    simp only [set_self,set_other (Nat.lt_succ_self j).ne]
    exact Iff.rfl

theorem stage_sentence (i : ℕ) (s : m.X) :
    Sentence s (fun j d τ => unaryStage i d (τ j)) := by
  obtain ⟨a,g,t⟩ := stage_formula i 0
  apply ((identity s).bind 0 (Display.basic g)).congr
  intro j _ d τ σ
  exact (t d _).trans (by simp only [set_self,id_eq])

theorem stage_accept (i : ℕ) (h : Large s) :
    Can (m.R.len s) (fun d τ => unaryStage i d (τ s)) := by
  have g : Tiny (m.R.len s) s := ⟨1,by rw [Nat.cast_one,mul_one]⟩
  have b := win_len h
  refine Can.steps b g (stage_sentence i _) ((Can.zero b).map ?_) ?_
  · intro d τ z
    rw [z]
    exact (d.I i).initial (d.I i).one (d.h.discrete.least _)
  intro j l
  exact (Can.succ b (g.fits.mono l.le)).map fun d τ e t => by
    rw [e]
    exact (d.I i).add t (d.I i).one

theorem exceeds (i : ℕ) : FormulaFor (fun d σ => (i:Y d) < σ 0) :=
  ((numeral .index i).toValue.lt index.toValue).defines (singleIndex 0)

def challenge (D : Diagonal) (U : UnaryTest) (k i : ℕ) : UnaryTest :=
  fun d x => (i:Y d) < x ∧ unaryStage i d x ∧ U d x ∧ found D.e (x*(k:Y d))

theorem challenge_formula (D : Diagonal) {U : UnaryTest} (g : FormulaFor (fun d σ => U d (σ 5)))
    (k i : ℕ) : FormulaFor (fun d σ => challenge D U k i d (σ 0)) := by
  have b (a r : ℕ) : FormulaFor (fun d σ => found (m := outer d) (σ a) (σ r)) := by
    have t : Frame.placed (a+r+1) dual (fun _ σ => (σ a,σ r)) :=
      ⟨⟨a,by omega,fun _ _ => rfl⟩,r,by omega,fun _ _ => rfl⟩
    exact found_reads t
  have e := Produces.inspect (Γ := .index)
    (f := fun m _ => (D.e:m.X)) (g := fun m x => x*(k:m.X))
    (H := fun _ x y => found x y) (Produces.nat _) (index.mul (numeral .index k)).toValue.graph
    (fun a r _ _ => b a r) (singleIndex 0)
  exact (exceeds i).conj ((stage_formula i 0).conj ((at_zero g).conj e))

end
end Rank.Gap.Check
