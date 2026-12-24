import Rank.AtomicMat

/-!
# Polynomial-induction matrices pass the original parser after translation
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}

open Sharp.Grammar Sharp.MatrixScan Sharp.Syntax
open FragLengthGraph (lengthF)
variable {p : Plan m}

theorem pristine : FragPresentation.Clean lengthF :=
  ⟨FragLengthGraph.length_wf,FragLengthGraph.length_omit,FragLengthGraph.length_fresh⟩

namespace Plan
variable (p : Plan m)

theorem mat_pad (i : m.X) (e : Mat x) : Mat (p.pad i x) :=
  (matrix_imp (form_shield _) e.1).mpr ⟨mat_shield (p.one.trans (p.big_index i x)),e⟩

theorem mat_unary (e : Mat x) : Mat (p.unary x) := by
  rw [unary]; split
  · exact e
  exact p.mat_pad _ e

theorem mat_pair (g : ∀ {u v : T m}, Mat u → Mat v → Mat (tok m δ ⋄ u ⋄ v))
    (a : Mat x) (b : Mat y) : Mat (p.pair δ x y) := by
  rw [pair]; split
  · exact g a b
  split
  · exact g a (p.mat_pad _ b)
  exact g (p.mat_pad _ a) (p.mat_pad _ b)

end Plan
namespace GuardRoom
variable (h : GuardRoom p lengthF)
include h

theorem mat_all (a : Guard lengthF x y) (b : Mat z) (k : Mat (p.U z)) :
    Mat (p.U (al x (im y z))) := by
  obtain ⟨g,d⟩ := h.guard a
  have s := guard_form a
  rw [al,im,p.U_all a.1.1 (tallies.form_imp s b.1),p.U_imp s b.1]
  apply p.mat_unary
  rw [Plan.pair]
  split
  · exact (matrix_bind pristine (p.renames _) (guard_form g) k.1).mpr ⟨g,k⟩
  exact (matrix_bind pristine (p.renames _) (guard_form g) (p.form_pad _ k.1)).mpr
    ⟨g,p.mat_pad _ k⟩

theorem matrix (u : Mat x) : Mat (p.U x) := by
  have t := WD.text (Part.id m).term
  refine word_induction (P := fun w => Mat w → Mat (p.U w))
    ((mat_elem t).imp (mat_elem (p.U_elem t))) ?_ u.1 u
  intro w wf ih g
  cases Print.view wf with
  | atom a => exact p.mat_atom a g
  | neg a =>
    have b := ih _ a (by rw [cat,st]; counting) ((matrix_neg a).mp g)
    rw [p.U_neg a]
    exact p.mat_unary ((matrix_neg b.1).mpr b)
  | @binary x y d q a b =>
    have e := ih _ a (by rw [cat,st,cat]; counting [nn (size y)])
    have f := ih _ b (by rw [cat,st,cat]; counting [nn (size x)])
    rcases q with rfl|rfl
    · obtain ⟨r,s⟩ := (matrix_imp a b).mp g
      rw [p.U_imp a b]
      exact p.mat_pair (fun l r => (matrix_imp l.1 r.1).mpr ⟨l,r⟩) (e r) (f s)
    · obtain ⟨r,s⟩ := (matrix_equiv a b).mp g
      rw [p.U_iff a b]
      exact p.mat_pair (fun l r => (matrix_equiv l.1 r.1).mpr ⟨l,r⟩) (e r) (f s)
  | @quantifier x v a b =>
    obtain ⟨y,z,rfl,c,k⟩ := (matrix_all pristine a).mp g
    have l := ih _ k.1 (by
      rw [cat,st,cat,cat,st,cat]
      counting [nn (size x),nn (size y)]) k
    exact h.mat_all c k l
  | bounded _ _ _ => exact (matrix_bd g).elim

end GuardRoom

end
end Rank.Warp

