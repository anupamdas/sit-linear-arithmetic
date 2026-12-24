import Rank.GuardMap

/-!
# Absence of the distinguished induction name in the translated atoms
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}

open Sharp.Grammar Sharp.MatrixScan Sharp.Syntax
open FragLengthGraph (lengthF)
variable {p : Plan m}

abbrev Mat (x : T m) := Sharp.Syntax.matrix tallies lengthF (W0 m) x

theorem mat_elem {A : Type} [Variables m A] [Boxed m A] {f : A → T m} (g : WD f) :
    m.E (fun x => Mat (f x)) :=
  g.test (F := fun d => (Sharp.Syntax.exam d).matrix) Sharp.Syntax.defined.matrix

theorem atom_mat (e : Atomic x) (f : Absent x) : Mat x := by
  refine ⟨e.sorted,?_,f,e.quiet.pass⟩
  cases e with
  | zero t => exact (WellBounds.tag (by decide : Tok.zero ≠ .bd)).mpr (.name t)
  | two d s t =>
    have g := (WellBounds.cat_iff (Closed.name s)).mpr ⟨.name s,.name t⟩
    exact (WellBounds.tag (by rintro rfl; simp at d)).mpr g
  | three d s t u =>
    have g := (WellBounds.cat_iff (Closed.name t)).mpr ⟨.name t,.name u⟩
    have l := (WellBounds.cat_iff (Closed.name s)).mpr ⟨.name s,g⟩
    exact (WellBounds.tag (by rintro rfl; simp at d)).mpr l

theorem no_head (l : δ ≠ Tok.tick) : Absent (tok m δ ⋄ x) ↔ Absent x := by
  rw [Absent.cat_iff (Sharp.MatrixScan.Ends.token l),and_iff_right (Absent.token l)]

theorem no_name (l : x.isName) : Absent (x ⋄ y) ↔ Absent x ∧ Absent y :=
  Absent.cat_iff (Sharp.MatrixScan.Ends.name l)

theorem no_refl (m : Engine) [Engine.Wide m] : Mat (refl0 m) := by
  have g := letter_name m 0
  have h := (Absent.name_iff g).mpr (fun e => (by decide : 0 ≠ (1:ℕ)) ((Sharp.MatrixScan.var_eq (W0 m) 0 1).mp e))
  exact atom_mat (.two (by decide : Tok.eq ∈ [Tok.eq,.succ,.le]) g g)
    ((no_head (by decide : Tok.eq ≠ Tok.tick)).mpr ((no_name g).mpr ⟨h,h⟩))

theorem mat_shield (l : 1 < j) : Mat (shield j) := by
  have e : var j ≠ letter m 1 := by
    rw [← var_nat,Nat.cast_one,ne_eq,Warp.var_eq]
    exact l.ne'
  have g := is_var j
  have h := (Absent.name_iff g).mpr e
  apply (matrix_imp (tallies.form_zero g) (form_refl m)).mpr
  exact ⟨atom_mat (.zero g) ((no_head (by decide : Tok.zero ≠ Tok.tick)).mpr h),no_refl m⟩

namespace Plan
variable (p : Plan m)
theorem no_rename (e : x.isName) (f : Absent x) : Absent (p.rename x) :=
  (Absent.name_iff (p.renames _)).mpr (p.stays e (by decide) ((Absent.name_iff e).mp f))

theorem mat_atom (e : Atomic x) (g : Mat x) : Mat (p.U x) := by
  have h := g.2.2.1
  apply atom_mat (p.U_atom e)
  cases e with
  | zero t =>
    rw [p.U_zero t,no_head (by decide : Tok.zero ≠ Tok.tick)]
    exact p.no_rename t ((no_head (by decide : Tok.zero ≠ Tok.tick)).mp h)
  | @two d x y q s t =>
    have a : d ≠ Tok.tick := by rintro rfl; simp at q
    rw [no_head a,no_name s] at h
    rw [p.U_two q s t,no_head a,no_name (p.renames _)]
    exact ⟨p.no_rename s h.1,p.no_rename t h.2⟩
  | @three d x y z q s t u =>
    have a : d ≠ Tok.tick := by rintro rfl; simp at q
    rw [no_head a,no_name s,no_name t] at h
    rw [p.U_three q s t u,no_head a,no_name (p.renames _),no_name (p.renames _)]
    exact ⟨p.no_rename s h.1,p.no_rename t h.2.1,p.no_rename u h.2.2⟩

end Plan

end
end Rank.Warp

