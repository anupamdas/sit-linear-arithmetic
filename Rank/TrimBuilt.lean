import Rank.Slice

/-!
# The external alphabet for trimmed long lines

Concatenation is iterated only a standard finite number of times.
The short pieces in the pool and the unary names can themselves
have nonstandard length.
-/
namespace Rank.Warp.Trim

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {x y z a b c p w : T m} {t n : m.X}
  {xs ys : List (T m)} {f : T m → T m}

inductive Built (n : m.X) (ys : List (T m)) : T m → Prop
  | short {x} : x ∈ ys → Built n ys x
  | name {x : T m} : x.isName → size x ≤ n → Built n ys x
  | lit (ts : List Tok) : Built n ys ((W0 m).R.word ts)
  | join {x y} : Built n ys x → Built n ys y → Built n ys (x ⋄ y)

/-- The cutoff t and the bound n are measured in printed symbols. -/
structure Result (t n : m.X) (xs ys : List (T m)) (f : T m → T m) : Prop where
  pool : ∀ y ∈ ys, size y ≤ t
  small : ∀ {x}, size x ≤ t → f x = x
  forms : ∀ {x}, Formed x → Formed (f x)
  built : ∀ {x}, x ∈ xs → Built n ys (f x)
  ax : ∀ {x}, x ∈ xs → (lab m).ax x → (lab m).ax (f x)
  mp : ∀ {x y}, im x y ∈ xs → Formed x → Formed y → f (im x y) = im (f x) (f y)
  gen : ∀ {x y : T m}, al x y ∈ xs → x.isName → Formed y → f (al x y) = al x (f y)

end
end Rank.Warp.Trim
