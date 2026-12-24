import Rank.LedgerRules
/-! # The entire finite test has short proofs of its numerical instances -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}

variable {R : ∀ m : Engine, Γ.Args m → MarksOn m} {f g : Expression Γ}

theorem proofSigned (k : Kit Γ R) (x : Value Γ f) (y : Value Γ g) :
    Signed Γ (fun m u => proofLaws (R m u) (f m u) (g m u)) :=
  ((k.read 4 x).imp ((k.read 2 y).imp ((k.read 4 (twoVal .imp x y)).imp (k.read 4 y)))).and
    ((k.read 1 x).imp ((k.read 4 y).imp
      ((k.read 0 (twoVal .all x y)).imp (k.read 4 (twoVal .all x y)))))

theorem lawsCertified : Certified laws := by
  intro Γ R t
  apply (t (here Γ)).all
  intro Δ p r _ x
  apply (t r).all
  intro Ξ q u _ y
  apply (t (r.comp u)).all
  intro _ _ e _ z
  have k := t ((r.comp u).comp e)
  have f := x.atSlots (u.comp e)
  have g := y.atSlots e
  exact (atomSigned k f g z).and
    ((logSigned (t.shift ((r.comp u).comp e)) f g z).and (proofSigned k f g))

theorem specCertified (ps fs : List Fm) : Certified (spec ps fs) := by
  intro Γ R t
  have k := t (here Γ)
  apply (nameCertified t).and
  apply (lawsCertified t).and
  apply (axiomCertified t).and
  apply Signed.and
  · apply Signed.every
    intro a _
    have x := (numeral Γ (code a)).toValue
    exact (k.read 0 x).imp (k.read 4 x)
  apply Signed.every
  intro a _
  exact (k.read 4 (numeral Γ (code a)).toValue).neg

variable [Engine.Wide m]

theorem oneCode (d : Tok) (x : T m) :
    c₁ d x.code = (tok m d ⋄ x).code := by rw [c₁,literal,join_code]

theorem twoCode (d : Tok) (x y : T m) :
    c₂ d x.code y.code = (tok m d ⋄ x ⋄ y).code := by rw [c₂,join_code,oneCode]

theorem threeCode (d : Tok) (x y z : T m) :
    c₃ d x.code y.code z.code = (tok m d ⋄ x ⋄ y ⋄ z).code := by rw [c₃,join_code,twoCode]


end
end Rank.Gap.Check

