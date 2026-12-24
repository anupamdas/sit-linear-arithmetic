import Rank.LedgerAtomic
/-! # Structural recognition on all the covered internal words -/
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


theorem log_part (l : laws m L) (u : Covers L x) (v : Covers L y) (w : Covers L z) :
    logLaws L x.code y.code z.code := (l _ u.root _ v.root _ w.root).2.1

theorem label_words (n : nameLaw m L) (l : laws m L)
    (e : ∀ i, m.E (fun x => L i x)) (h : Formed x) : SoundAt L x := by
  refine word_induction (sound_elem e) ?_ h
  intro w f ih u
  cases Print.view f with
  | atom a => exact atom_step n l a u
  | @neg x a =>
    have c := u.right
    have y := ih x a (by rw [cat,st]; counting) c
    have v := (log_part l c c c).1 y.1
    rw [oneCode] at v
    exact ⟨(v u.root).1,fun t => (v u.root).2 (y.2 ((matrix_neg a).mp t))⟩
  | @binary x y d g a b =>
    have p := u.right.left
    have q := u.right.right
    have i := ih x a (by rw [cat,st,cat]; counting [nn (size y)]) p
    have j := ih y b (by rw [cat,st,cat]; counting [nn (size x)]) q
    have v := (log_part l p q p).2.1 i.1 j.1
    rw [twoCode,twoCode] at v
    rcases g with rfl|rfl
    · refine ⟨(v.1 u.root).1,fun t => (v.1 u.root).2 ?_⟩
      have z := (matrix_imp a b).mp t
      exact ⟨i.2 z.1,j.2 z.2⟩
    refine ⟨(v.2 u.root).1,fun t => (v.2 u.root).2 ?_⟩
    have z := (matrix_equiv a b).mp t
    exact ⟨i.2 z.1,j.2 z.2⟩
  | @bounded x y z a b c =>
    have p := u.right.left
    have q := u.right.right.left
    have r := u.right.right.right
    have i := ih z c (by rw [cat,st,cat,cat]; counting [nn (size x),nn (size y)]) r
    have v := (log_part l p q r).2.2.2.1 ((nameExact n p.root).mpr a)
      ((nameExact n q.root).mpr b) i.1
    rw [threeCode] at v
    exact ⟨v u.root,fun t => (matrix_bd t).elim⟩

  | @quantifier x y a b =>
    have p := u.right.left
    have q := u.right.right
    have j := (nameExact n p.root).mpr a
    have i := ih y b (by rw [cat,st,cat]; counting [nn (size x)]) q
    have v := (log_part l p q p).2.2.1 j i.1
    rw [twoCode] at v
    refine ⟨v u.root,?_⟩
    intro t
    obtain ⟨g,z,rfl,hg,hz⟩ := (matrix_all FragU.cleanLength a).mp t
    have g' := q.right.left
    have z' := q.right.right
    have k := ih g (Sharp.Syntax.guard_form hg)
      (by rw [cat,st,cat,cat,st,cat]; counting [nn (size x),nn (size z)]) g'
    have r := ih z hz.1 (by rw [cat,st,cat,cat,st,cat]; counting [nn (size x),nn (size g)]) z'
    have law := (log_part l p g' z').2.2.2.2 j k.1 (r.2 hz) ((sharpExact n p.root g').mpr hg)
    rw [twoCode,twoCode] at law
    exact law u.root

end
end Rank.Gap.Check

