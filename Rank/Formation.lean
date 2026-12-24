import Rank.Equations

/-!
# Structural induction inside the ambient arithmetic
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


theorem word_induction {P : T m → Prop} (e : m.E (fun i => P (text i)))
    (s : ∀ x, Formed x → (∀ y, Formed y → size y < size x → P y) → P x)
    (a : Formed w) : P w := by
  have d := (WD.text (Part.id m).term).formed.imp e
  have r : Formed (text w.code) → P (text w.code) := by
    refine d.strong ?_
    intro j _ ih f
    apply s _ f
    intro y h b
    have t := ih y.code (before_text b)
    rw [as_text] at t
    exact t h
  rw [as_text] at r
  exact r a

theorem form_induction {P : T m → Prop} (e : m.E (fun i => P (text i)))
    (a : ∀ {x}, Atomic x → P x)
    (b : ∀ {x}, Formed x → P x → P (ng x))
    (c : ∀ {x y}, Formed x → Formed y → P x → P y → P (im x y))
    (d : ∀ {x y}, Formed x → Formed y → P x → P y → P (bi x y))
    (f : ∀ {x y : T m}, x.isName → Formed y → P y → P (al x y))
    (g : ∀ {x y z : T m}, x.isName → y.isName → Formed z → P z → P (bd x y z))
    (h : Formed w) : P w := by
  refine word_induction e ?_ h
  intro x fx ih
  cases Print.view fx with
  | atom t => exact a t
  | @neg u t => exact b t (ih _ t (by rw [cat,st]; counting))
  | @binary u v t k x y =>
    have j := ih _ x (by rw [cat,st,cat]; counting [nn (size v)])
    have l := ih _ y (by rw [cat,st,cat]; counting [nn (size u)])
    rcases k with rfl|rfl
    · exact c x y j l
    · exact d x y j l
  | @quantifier u v x y => exact f x y (ih _ y (by rw [cat,st,cat]; counting [nn (size u)]))
  | @bounded u v z x y t =>
    exact g x y t (ih _ t (by rw [cat,st,cat,cat]; counting [nn (size u),nn (size v)]))

open Sharp.Grammar

theorem form_refl (m : Engine) [Engine.Wide m] : Formed (refl0 m) :=
  tallies.form_eq (letter_name m 0) (letter_name m 0)

theorem form_shield (j : m.X) : Formed (shield j) :=
  tallies.form_imp (tallies.form_zero (is_var j)) (form_refl m)

namespace Plan
variable (p : Plan m)
theorem form_pad (i : m.X) (e : Formed x) : Formed (p.pad i x) :=
  tallies.form_imp (form_shield _) e

theorem form_unary (e : Formed x) : Formed (p.unary x) := by
  rw [unary]; split
  · exact e
  · exact p.form_pad _ e

theorem form_pair (h : ∀ {x y : T m}, Formed x → Formed y → Formed (tok m δ ⋄ x ⋄ y))
    (e : Formed x) (g : Formed y) : Formed (p.pair δ x y) := by
  rw [pair]; split
  · exact h e g
  split
  · exact h e (p.form_pad _ g)
  exact h (p.form_pad _ e) (p.form_pad _ g)

end Plan


end
end Rank.Warp

