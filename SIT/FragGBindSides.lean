import SIT.FragGBindReadBase
import SIT.FragCalcNameNodes

/-!
# Side conditions at a guarded universal

Both operands are charged to actual occurrences inside the source
binder. Their disjointness proof is computed on their unary names.
-/
namespace SIT.FragNode.GBind
open FragPositive FragCheck.Pattern FragScan FragBuss Form
open FragModal.Replay (Available)
open FragModal.Model (print)
open FragName.Templates (wrap Separation apartLine)
open Names (bundle hp)
variable {D : Type} {R : Ops D} {i : Nat}

theorem input_le (hi : 1 ≤ i) {H : R.Models i} {u : Tree}
    {ρ : Nat → H.ring.Word} {a : H.ring.Word} (j : Nat) (hj : j ∈ u.used ∨ j = 0) :
    R.le (ρ j).scale (FragModal.Replay.weight (bundle H hi)
      ((words H hi).R.word [.all] ⋄ ρ 0 ⋄ (words H hi).R.word [.imp] ⋄ u.eval ρ ⋄ a)) := by
  let m := words H hi
  let x := m.R.word [.all] ⋄ ρ 0 ⋄ m.R.word [.imp] ⋄ u.eval ρ ⋄ a
  have occ : Occurs m.stream (ρ j) x := by
    rcases hj with h|rfl
    · exact ((((Tree.occurs (m := m) (ρ := ρ) h).left a).right _).right _).right _
    · exact ((Occurs.self m.stream (ρ 0)).left _).right _
  refine m.R.trans ?_ (m.R.le_mul_of_pos_right x.scale ((m.R.lt_emb 0 16).mpr (by decide)))
  obtain ⟨l,r,e⟩ := occ
  rw [e]
  exact m.R.trans (FragWord.Word.left_le_cat_scale m.ind _ r)
    (FragWord.Word.right_le_cat_scale m.ind l _)

theorem sides (hi : 1 ≤ i) (W : List Nat) {H : R.Models i} {K E : Nat}
    (sep : Separation (hp hi) i hi W E) (le : E+E ≤ K)
    {t q a : H.ring.Word} {u : Tree} {ρ : Nat → H.ring.Word} {z f : P → H.ring.Word}
    (valid : Valid (m := words H hi) u ρ) (rd : Read (m := words H hi) W t ρ a u z)
    (eq : ∀ j, wrap (m := bundle H hi) (hp hi) W (f j) = z j)
    (j : Nat) (hj : j ∈ u.used) (ne : j ≠ 0) :
    Available (m := bundle H hi) (hp hi) (table H hi) K q
      ((words H hi).R.word [.all] ⋄ ρ 0 ⋄ (words H hi).R.word [.imp] ⋄ u.eval ρ ⋄ a)
      (print (m := bundle H hi) (hp hi) f ((aside j).subst (pass W 0))) := by
  have h := Names.graph_apart_available (q := q) sep (rd.input j hj) rd.binder
    (valid.2 j hj ne).2 (input_le hi (a := a) j (.inl hj))
    (input_le hi (u := u) (a := a) 0 (.inr rfl)) le
  rw [← eq,← eq] at h
  rw [aside,subst,subst,subst,subst,subst,print,print,print,Equation.print_pass (hp hi),Equation.print_pass (hp hi)]
  exact h

end SIT.FragNode.GBind
