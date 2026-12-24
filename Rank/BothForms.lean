import Rank.Agreement

/-!
# Agreement on all words in level-one models
-/

namespace Rank.Positive

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Rank.Print
open scoped SIT.Sharp
open SIT.FragLengthGraph (lengthF)
noncomputable section
variable {M : FragTable.Model} {w x y z a b t : X M} {i k : ℕ} {e : Bool} {Γ : Ctx M.D}


open Sharp.Grammar

theorem args_iff (bs : List Bool) (u : ∀ a : X M, Sharp.Inside a x → (Formed a ↔ F a)) :
    Args Formed bs x ↔ FragScan.Grammar.Args (m := M) F bs x := by
  induction bs generalizing x with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    rw [Args,FragScan.Grammar.Args]
    refine exists_congr fun a => exists_congr fun v => and_congr_right ?_
    rintro rfl
    refine and_congr ?_ (ih (fun a d => u a (d.trans (Sharp.Inside.right _ _))))
    cases b
    · exact Iff.rfl
    · exact u a (Sharp.Inside.left _ _)

theorem local_iff (q : ∀ a : X M, Sharp.Inside a x → M.R.LT a.scale x.scale →
    (Formed a ↔ F a)) : Formed x ↔ F x := by
  refine Tallies.form_iff.trans (Iff.trans ?_ FragScan.Grammar.Tallies.form_iff.symm)
  refine exists_congr fun d => and_congr_right fun _ => exists_congr fun y =>
    and_congr_right ?_
  rintro rfl
  have z : FragScan.Grammar.slots d = slots d := by cases d <;> rfl
  rw [z]
  apply args_iff
  intro a u
  exact q _ (u.trans (Sharp.Inside.right _ _)) (below_tag u)

/-- Equality of the two all-model parsers by induction on factors
of the actual input. The old positive induction is applied to a
level-one formula with the sharp census tapes as fixed parameters. -/
theorem form_iff (x : X M) : Formed x ↔ F x := by
  apply Sharp.Counted.withWord (m := W (H M)) (Ctx.start M.O) x
  intro Γ _ _ σ y hy hx
  apply Ctx.withWord (H := M.h) hy x
  intro Δ r e τ j hj h
  have v : Sharp.Inside x x ∧ (Formed x ↔ F x) := by
    refine WNum.inductFactor (H := M.h) h (Nat.le_refl _) hj
      (P := fun _ a => Sharp.Inside a x ∧
        (Formed (h := H M) a ↔ F (M := M) a)) ?_ ?_
    · intro Θ s u z f
      exact (both_on_factors (M := M) (hx.lift (e.comp u)) (h.lift u) f).yes
    intro a h' ih
    exact ⟨h',local_iff (M := M) (fun b t l => (ih b t l).2)⟩
  exact v.2

theorem guards (x g : X M) :
    Sharp.Syntax.Guard lengthF x g ↔ FragPresentation.Guard (m := M) lengthF x g := by
  rfl

theorem bounds (x : X M) :
    Sharp.MatrixScan.WellBounds x ↔ FragMatrixScan.WellBounds (m := M) x := by
  rfl


end
end Rank.Positive

