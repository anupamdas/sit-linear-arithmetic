import Rank.TrimMatrix

/-!
# Literal axiom diagrams under the finite replacement

A formula argument is mapped through f. Names are copied, so every
disequality in a schema remains true verbatim.
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

open Sharp.Mark Sharp.Grammar
open Sharp.Recast.Axiom (Env Scheme)
open Sharp.Recast.Axiom.Term (Kind)

variable {u v w' : Bool} {δ : Tok} {ρ : Env (W0 m)} {τ : Sharp.Recast.Axiom.Term}

def image (f : T m → T m) (ρ : Env (W0 m)) : Env (W0 m)
  | .name i => ρ (.name i)
  | u => f (ρ u)

def action (f : T m → T m) (u : Bool) (x : T m) : T m := if u then f x else x

namespace Solved
variable (r : Solved t p f)
include r

theorem slot1 (s : slots δ = [u]) (a : Kind u x)
    (h : Marked p (tok m δ ⋄ x)) :
    f (tok m δ ⋄ x) = tok m δ ⋄ action f u x := by
  cases δ <;> simp [slots] at s
  · subst u; exact r.atom h (.zero a)
  · subst u; exact r.neg h a

theorem slot2 (s : slots δ = [u,v]) (a : Kind u x) (b : Kind v y)
    (h : Marked p (tok m δ ⋄ x ⋄ y)) :
    f (tok m δ ⋄ x ⋄ y) = tok m δ ⋄ action f u x ⋄ action f v y := by
  cases δ <;> simp [slots] at s <;> obtain ⟨rfl,rfl⟩ := s
  · exact r.atom h (.two (by decide) a b)
  · exact r.atom h (.two (by decide) a b)
  · exact r.atom h (.two (by decide) a b)
  · exact r.imp h a b
  · exact r.iff h a b
  · exact r.all h a b

theorem slot3 (s : slots δ = [u,v,w']) (a : Kind u x) (b : Kind v y) (c : Kind w' z)
    (h : Marked p (tok m δ ⋄ (x ⋄ y) ⋄ z)) :
    f (tok m δ ⋄ (x ⋄ y) ⋄ z) =
      tok m δ ⋄ (action f u x ⋄ action f v y) ⋄ action f w' z := by
  rw [Sharp.assoc] at h
  rw [Sharp.assoc,Sharp.assoc (action f u x)]
  cases δ <;> simp [slots] at s <;> obtain ⟨rfl,rfl,rfl⟩ := s
  · exact r.atom h (.three (by decide) a b c)
  · exact r.atom h (.three (by decide) a b c)
  · exact r.bounded h a b c

theorem checks (e : ∀ x, has p x ↔ x ∈ xs) (a : τ.checks ρ) :
    τ.checks (image f ρ) := by
  induction τ with
  | lit => trivial
  | name i => exact a
  | arg i => exact r.forms e (ρ (.arg i)) a
  | matrix => exact r.matrix e (ρ .matrix) a
  | one _ _ l => exact l a
  | two _ _ _ l j => exact ⟨l a.1,j a.2⟩
  | three _ _ _ _ l j k => exact ⟨l a.1,j a.2.1,k a.2.2⟩

end Solved

end
end Rank.Warp.Trim
