import Rank.Signs

/-!
# Positive-level propositional rank equations
-/

namespace Rank.Positive

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Rank.Print
open scoped SIT.Sharp
open SIT.FragLengthGraph (lengthF)
noncomputable section
variable {M : FragTable.Model} {w x y z a b t : X M} {i k : ℕ} {e : Bool} {Γ : Ctx M.D}


open Sharp.Grammar
open Sharp.MatrixScan (WellBounds Closed)
open FragCheck

theorem atomic_bounds (p : Atomic x) : WellBounds x := by
  cases p with
  | zero z =>
    exact (WellBounds.tag (by decide : Tok.zero ≠ .bd)).mpr (.name z)
  | two d a b =>
    have t := (WellBounds.cat_iff (Closed.name a)).mpr ⟨.name a,.name b⟩
    exact (WellBounds.tag (by rintro rfl; simp at d)).mpr t
  | three d a b c =>
    have t := (WellBounds.cat_iff (Closed.name b)).mpr ⟨.name b,.name c⟩
    have t' := (WellBounds.cat_iff (Closed.name a)).mpr ⟨.name a,t⟩
    exact (WellBounds.tag (by rintro rfl; simp at d)).mpr t'

theorem atom (p : Atomic x) (e : Bool) (k : ℕ) : pass x e k := by
  have f := (form_iff x).mp p.sorted
  refine ⟨atomic_bounds p,?_⟩
  cases p with
  | zero z =>
    apply (Guarded.head (by decide : Tok.zero ≠ .all) f _ _ _).mpr
    simp [Fold.body,Fold.token_eq]
  | two d a b =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl <;>
      apply (Guarded.head _ f _ _ _).mpr <;>
      first | decide | simp [Fold.body,Fold.token_eq]
  | three d a b c =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl <;>
      apply (Guarded.head _ f _ _ _).mpr <;>
      first | decide | simp [Fold.body,Fold.token_eq]

theorem negative (p : Formed x) (e : Bool) (k : ℕ) :
    pass (tag (H M) .neg ⋄ x) e k ↔ pass x (!e) k :=
  and_congr (WellBounds.tag (by decide))
    (Guarded.neg ((form_iff _).mp (tallies.form_neg p)) ((form_iff x).mp p) _ _ _)

theorem binary (p : Formed x) (q : Formed y) (e : Bool) (k : ℕ) :
    pass (tag (H M) .imp ⋄ x ⋄ y) e k ↔ pass x (!e) k ∧ pass y e k := by
  have t := (form_iff _).mp (tallies.form_imp p q)
  refine (and_congr ((WellBounds.tag (by decide : Tok.imp ≠ .bd)).trans
    (WellBounds.cat_iff p.closedScan)) (Guarded.imp t
      ((form_iff x).mp p) ((form_iff y).mp q) lengthF k e)).trans ?_
  exact and_and_and_comm

theorem equiv (p : Formed x) (q : Formed y) (e : Bool) (k : ℕ) :
    pass (tag (H M) .iff ⋄ x ⋄ y) e k ↔
      (pass x (!e) k ∧ pass y e k) ∧ (pass y (!e) k ∧ pass x e k) := by
  have t := (form_iff _).mp (tallies.form_iff_tag p q)
  refine (and_congr ((WellBounds.tag (by decide : Tok.iff ≠ .bd)).trans
    (WellBounds.cat_iff p.closedScan)) (Guarded.iff t
      ((form_iff x).mp p) ((form_iff y).mp q) lengthF k e)).trans ?_
  cases e <;> simp only [pass,Bool.not_true,Bool.not_false] <;> tauto


end
end Rank.Positive

