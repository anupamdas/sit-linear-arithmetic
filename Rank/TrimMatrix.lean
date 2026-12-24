import Rank.TrimGuard

/-!
# Preservation of the actual sharply bounded matrix test with MSP
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar
open FragLengthGraph (lengthF)

namespace Solved

variable (r : Solved t p f) (e : ∀ x, has p x ↔ x ∈ xs)
include r e

open Sharp.Syntax (matrix_neg matrix_imp matrix_equiv matrix_bd matrix_all)

abbrev Mat (x : T m) := Sharp.Syntax.matrix tallies lengthF (W0 m) x

theorem matrix : ∀ x, Mat x → Mat (f x) := by
  refine finite_induction e (fun x => Mat x → Mat (f x)) ?_ ?_
  · intro x h a
    rcases le_or_gt (size x) t with b|b
    · rwa [r.small b]
    rw [r.unmarked h b,Mat,fallback,Sharp.Syntax.matrix_standard,← Sharp.levelZero_admits]
    exact ⟨rfl,trivial,by decide⟩
  intro x h ih g
  cases Print.view g.1 with
  | atom a => rwa [r.atom h a]
  | neg a =>
    rw [r.neg h a]
    exact (matrix_neg (r.forms e _ a)).mpr
      (ih _ (shorter (neg_child a)) ((matrix_neg a).mp g))
  | binary k a b =>
    rcases k with rfl|rfl
    · rw [r.imp h a b]
      obtain ⟨u,v⟩ := (matrix_imp a b).mp g
      exact (matrix_imp (r.forms e _ a) (r.forms e _ b)).mpr
        ⟨ih _ (shorter (imp_child a b false)) u,ih _ (shorter (imp_child a b true)) v⟩
    · rw [r.iff h a b]
      obtain ⟨u,v⟩ := (matrix_equiv a b).mp g
      exact (matrix_equiv (r.forms e _ a) (r.forms e _ b)).mpr
        ⟨ih _ (shorter (iff_child a b false)) u,ih _ (shorter (iff_child a b true)) v⟩
  | quantifier a b =>
    rw [r.all h a b]
    obtain ⟨u,v,rfl,guard,d⟩ := (matrix_all FragU.cleanLength a).mp g
    obtain ⟨link,inside⟩ := closure h guard d.1
    have hu := Sharp.Syntax.guard_form guard
    have ev := ih v ((shorter (imp_child hu d.1 true)).trans (shorter (all_child a b))) d
    rw [r.imp link hu d.1,r.fixed e u hu inside]
    exact (matrix_all FragU.cleanLength a).mpr ⟨u,f v,rfl,guard,ev⟩
  | bounded a b c => exact (matrix_bd g).elim

end Solved

end
end Rank.Warp.Trim
