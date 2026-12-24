import Rank.Margins

/-!
# Atomic diagrams and equality-mediated binding at reserved names
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Narrow
variable (p : Plan m)

theorem zero (s : x.isName) : Narrow p 2 (ze x) (ze (p.rename x)) :=
  ⟨(Atomic.zero s).sorted,((Band.tag _ _).join (p.near_name _)).weaken
    (by rw [Nat.cast_ofNat]; counting [p.floor]),fun _ => p.U_zero s⟩
theorem two (t : δ ∈ [Tok.eq,.succ,.le]) (a : x.isName) (b : y.isName) :
    Narrow p 3 (tok m δ ⋄ x ⋄ y) (tok m δ ⋄ p.rename x ⋄ p.rename y) :=
  ⟨(Atomic.two t a b).sorted,((Band.tag _ _).join ((p.near_name _).join
    (p.near_name _))).weaken (by rw [Nat.cast_ofNat]; counting [p.floor]),fun _ => p.U_two t a b⟩
theorem three (t : δ ∈ [Tok.add,.mul]) (a : x.isName) (b : y.isName) (c : z.isName) :
    Narrow p 4 (tok m δ ⋄ (x ⋄ y) ⋄ z)
      (tok m δ ⋄ (p.rename x ⋄ p.rename y) ⋄ p.rename z) := by
  rw [Sharp.assoc x y,Sharp.assoc (p.rename x) (p.rename y)]
  exact ⟨(Atomic.three t a b c).sorted,((Band.tag _ _).join ((p.near_name _).join
    ((p.near_name _).join (p.near_name _)))).weaken (by rw [Nat.cast_ofNat]; counting [p.floor]),
    fun _ => p.U_three t a b c⟩

theorem eq (a : x.isName) (b : y.isName) :
    Narrow p 3 (eqw x y) (eqw (p.rename x) (p.rename y)) :=
  two p (δ := .eq) (by decide) a b

variable {p} in
theorem pin {j : ℕ} {n : ℕ} (k : j ≤ 4) (h : z.isName) (a : Narrow p n x y) :
    Narrow p (1+(1+(1+3+n))) (al (letter m j) (im (eqw (letter m j) z) x))
      (al (letter m j) (im (eqw (letter m j) (p.rename z)) y)) := by
  have t := letter_name m j
  have u := ((eq p t h).imp a).all t
  rw [p.special k] at u
  exact u

end Narrow


end
end Rank.Warp

