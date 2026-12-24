import Rank.LedgerScan
/-! # Atomic cases for the covered entries -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}

open FragCheck.Pattern (Occurs)
variable [Engine.Wide m] {L : MarksOn m} {x y z a b g : T m} {ps fs : List Fm}
open Sharp.MatrixScan
open Sharp.Syntax (matrix_neg matrix_imp matrix_equiv matrix_bd matrix_all)


theorem distinctName (h : x.isName) (g : Absent x) :
    x.code ≠ (pack (varWord 1) : m.X) := by
  rw [literal]
  exact mt eqcode.mpr ((Absent.name_iff h).mp g)

theorem atom_step (n : nameLaw m L) (l : laws m L) (a : Atomic x) :
    SoundAt L x := by
  intro u
  cases a with
  | @zero x hx =>
    have xc := u.right.root
    have j := (nameExact n xc).mpr hx
    have v := ((l _ xc _ xc _ xc).1 j j j).1
    rw [oneCode] at v
    refine ⟨(v u.root).1,fun t => (v u.root).2 ?_⟩
    have g := distinctName hx ((no_head (by decide : Tok.zero ≠ Tok.tick)).mp t.2.2.1)
    exact ⟨g,g,g⟩
  | @two d x y q hx hy =>
    have xc := u.right.left.root
    have yc := u.right.right.root
    have j := (nameExact n xc).mpr hx
    have k := (nameExact n yc).mpr hy
    have v := ((l _ xc _ yc _ xc).1 j k j).2.1 d q
    rw [twoCode] at v
    refine ⟨(v u.root).1,fun t => (v u.root).2 ?_⟩
    have e : d ≠ Tok.tick := by rintro rfl; simp at q
    obtain ⟨g,h⟩ := (no_name hx).mp ((no_head e).mp t.2.2.1)
    exact ⟨distinctName hx g,distinctName hy h,distinctName hx g⟩
  | @three d x y z q hx hy hz =>
    have xc := u.right.left.root
    have yc := u.right.right.left.root
    have zc := u.right.right.right.root
    have j := (nameExact n xc).mpr hx
    have k := (nameExact n yc).mpr hy
    have r := (nameExact n zc).mpr hz
    have v := ((l _ xc _ yc _ zc).1 j k r).2.2 d q
    rw [threeCode] at v
    refine ⟨(v u.root).1,fun t => (v u.root).2 ?_⟩
    have e : d ≠ Tok.tick := by rintro rfl; simp at q
    obtain ⟨g,h⟩ := (no_name hx).mp ((no_head e).mp t.2.2.1)
    obtain ⟨p,o⟩ := (no_name hy).mp h
    exact ⟨distinctName hx g,distinctName hy p,distinctName hz o⟩

end
end Rank.Gap.Check

