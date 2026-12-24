import Rank.TrimGuard

/-!
# Every retained output word is a finite concatenation

Atomic arguments and binders use literal model names. Short formula
pieces use the charged pool. No bound on the number of short printed
lines is needed.
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar

theorem Built.tag (d : Tok) : Built n ys (tok m d) := .lit [d]

theorem Built.atom (a : Atomic x) (b : size x ≤ n) : Built n ys x := by
  cases a with
  | @zero x hx =>
    rw [cat] at b
    exact .join (.tag _) (.name hx (le_add_self.trans b))
  | @two d x y q hx hy =>
    rw [cat,cat] at b
    exact .join (.tag _) (.join (.name hx (le_self_add.trans (le_add_self.trans b)))
      (.name hy (le_add_self.trans (le_add_self.trans b))))
  | @three d x y z q hx hy hz =>
    rw [cat,cat,cat] at b
    exact .join (.tag _) (.join (.name hx (le_self_add.trans (le_add_self.trans b)))
      (.join (.name hy (le_self_add.trans (le_add_self.trans (le_add_self.trans b))))
        (.name hz (le_add_self.trans (le_add_self.trans (le_add_self.trans b))))))

theorem Solved.built (r : Solved t p f) (e : ∀ x, has p x ↔ x ∈ xs) :
    ∀ x, Kept p x → Formed x → size x ≤ n → Built n (pool t xs) (f x) := by
  refine finite_induction e (fun x =>
    Kept p x → Formed x → size x ≤ n → Built n (pool t xs) (f x)) ?_ ?_
  · intro x h g _ _
    rcases le_or_gt (size x) t with b|b
    · rw [r.small b]; exact .short (pool_kept e g b)
    rw [r.unmarked h b]; exact .lit _
  intro x h ih _ g b
  have act {i : Bool} {y : T m} (a : child i x y) : Built n (pool t xs) (f y) :=
    ih _ (shorter a) (.inr ⟨_,h,i,a⟩) (child_form a) ((shorter a).le.trans b)
  cases Print.view g with
  | atom a => rw [r.atom h a]; exact .atom a b
  | neg a => rw [r.neg h a]; exact .join (.tag _) (act (neg_child a))
  | binary k a c =>
    rcases k with rfl|rfl
    · rw [r.imp h a c]
      exact .join (.tag _) (.join (act (imp_child a c false)) (act (imp_child a c true)))
    · rw [r.iff h a c]
      exact .join (.tag _) (.join (act (iff_child a c false)) (act (iff_child a c true)))
  | quantifier a c =>
    rw [r.all h a c]
    rw [cat,cat] at b
    exact .join (.tag _) (.join (.name a (le_self_add.trans (le_add_self.trans b)))
      (act (all_child a c)))
  | bounded a c d =>
    rw [r.bounded h a c d]
    rw [cat,cat,cat] at b
    exact .join (.tag _) (.join (.name a (le_self_add.trans (le_add_self.trans b)))
      (.join (.name c (le_self_add.trans (le_add_self.trans (le_add_self.trans b))))
        (act (bd_child a c d))))


end
end Rank.Warp.Trim
