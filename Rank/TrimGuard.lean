import Rank.TrimRules

/-!
# Literal preservation of guards

Induction over the finite set of marked words suffices even for guards
with nonstandard unary names. This is separate from the structural
induction used by the ambient syntax checker.
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar
open FragLengthGraph (lengthF)

theorem shorter {i : Bool} (h : child i x y) : size y < size x := by
  obtain ⟨_,u,rfl,d,_,rfl,hb⟩ := h
  obtain ⟨l,r,g⟩ := body_inside hb
  change u = l ⋄ y ⋄ r at g
  rw [g,cat,st,cat,cat]
  counting [nn (size l),nn (size r)]

def Full (p x : T m) := ∀ {i y}, pick i x y → Marked p y

theorem Full.child {i : Bool} (h : Full p x) (g : child i x y) : Full p y :=
  fun {j _} e => h (i := i::j) ⟨y,g,e⟩

namespace Solved

variable (r : Solved t p f) (e : ∀ x, has p x ↔ x ∈ xs)
include r e

theorem fixed : ∀ x, Formed x → Full p x → f x = x := by
  refine finite_induction e (fun x => Formed x → Full p x → f x = x) ?_ ?_
  · intro x a _ h
    exact (a (h (i := []) rfl)).elim
  intro x h ih g d
  have act {i : Bool} {y : T m} (a : child i x y) : f y = y :=
    ih _ (shorter a) (child_form a) (d.child a)
  cases Print.view g with
  | atom a => exact r.atom h a
  | neg a => rw [r.neg h a,act (neg_child a)]
  | @binary x y _ k a b =>
    rcases k with rfl|rfl
    · rw [r.imp h a b,show f x = x from act (imp_child a b false),show f y = y from act (imp_child a b true)]
    · rw [r.iff h a b,show f x = x from act (iff_child a b false),show f y = y from act (iff_child a b true)]
  | quantifier a b => rw [r.all h a b,act (all_child a b)]
  | bounded a b c => rw [r.bounded h a b c,act (bd_child a b c)]

theorem forms : ∀ x, Formed x → Formed (f x) := by
  refine finite_induction e (fun x => Formed x → Formed (f x)) ?_ ?_
  · intro x h a
    rcases le_or_gt (size x) t with b|b
    · rwa [r.small b]
    rw [r.unmarked h b]; exact tallies.form_word _
  intro x h ih g
  have act {i : Bool} {y : T m} (a : child i x y) : Formed (f y) :=
    ih _ (shorter a) (child_form a)
  cases Print.view g with
  | atom a => rw [r.atom h a]; exact a.sorted
  | neg a => rw [r.neg h a]; exact tallies.form_neg (act (neg_child a))
  | @binary x y _ k a b =>
    rcases k with rfl|rfl
    · rw [r.imp h a b]
      exact tallies.form_imp (act (imp_child a b false)) (act (imp_child a b true))
    · rw [r.iff h a b]
      exact tallies.form_iff_tag (act (iff_child a b false)) (act (iff_child a b true))
  | quantifier a b =>
    rw [r.all h a b]; exact tallies.form_all a (act (all_child a b))
  | bounded a b c =>
    rw [r.bounded h a b c]; exact tallies.form_bd a b (act (bd_child a b c))

end Solved

end
end Rank.Warp.Trim
