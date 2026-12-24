import Rank.SourceLawsBasis

/-! Standard truth of the atomic and composite formation laws. -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section

set_option maxRecDepth 4096
namespace Real
open Sharp.Grammar Sharp.MatrixScan Sharp.Syntax
open FragLengthGraph (lengthF)

local notation "N" => Engine.std
variable {Δ : Fm → Prop} {U : Engine.std.X → Prop} {x y z : Engine.std.X} {a b c : T N}



theorem atom (Δ : Fm → Prop) (U : Engine.std.X → Prop) (x y z : Engine.std.X) :
    atomLaws (own Δ U) x y z := by
  intro u v w
  obtain ⟨a,rfl,h⟩ := one u
  obtain ⟨b,rfl,g⟩ := one v
  obtain ⟨c,rfl,t⟩ := one w
  refine ⟨?_,?_,?_⟩
  · rw [oneCode]
    have e : Atomic (tok N .zero ⋄ a) := .zero h
    apply keep e.sorted
    exact fun r => atom_mat e ((no_head (by decide : Tok.zero ≠ .tick)).mpr (avoid h r.1))
  · intro l d
    rw [twoCode]
    have e : Atomic (tok N l ⋄ a ⋄ b) := .two d h g
    have q : l ≠ Tok.tick := by rintro rfl; simp at d
    apply keep e.sorted
    exact fun r => atom_mat e ((no_head q).mpr ((no_name h).mpr
      ⟨avoid h r.1,avoid g r.2.1⟩))
  intro l d
  rw [threeCode]
  have e : Atomic (tok N l ⋄ a ⋄ b ⋄ c) := .three d h g t
  have q : l ≠ Tok.tick := by rintro rfl; simp at d
  apply keep e.sorted
  exact fun r => atom_mat e ((no_head q).mpr ((no_name h).mpr
    ⟨avoid h r.1,(no_name g).mpr ⟨avoid g r.2.1,avoid t r.2.2⟩⟩))

theorem log (Δ : Fm → Prop) (U : Engine.std.X → Prop) (x y z : Engine.std.X) :
    logLaws (own Δ U) x y z := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v
    obtain ⟨a,rfl,h⟩ := two v
    rw [oneCode]
    exact keep (tallies.form_neg h) (fun u => (matrix_neg h).mpr (matrix u))
  · intro v t
    obtain ⟨a,rfl,h⟩ := two v
    obtain ⟨b,rfl,g⟩ := two t
    rw [twoCode,twoCode]
    exact ⟨keep (tallies.form_imp h g) (fun u => (matrix_imp h g).mpr ⟨matrix u.1,matrix u.2⟩),
      keep (tallies.form_iff_tag h g) (fun u => (matrix_equiv h g).mpr ⟨matrix u.1,matrix u.2⟩)⟩
  · intro v t
    obtain ⟨a,rfl,h⟩ := one v
    obtain ⟨b,rfl,g⟩ := two t
    rw [twoCode]
    exact fun u => ⟨u.1,_,rfl,tallies.form_all h g⟩
  · intro v t r
    obtain ⟨a,rfl,h⟩ := one v
    obtain ⟨b,rfl,g⟩ := one t
    obtain ⟨c,rfl,l⟩ := two r
    rw [threeCode]
    exact fun u => ⟨u.1,_,rfl,tallies.form_bd h g l⟩
  intro v t r
  obtain ⟨a,rfl,h⟩ := one v
  obtain ⟨b,rfl,g⟩ := two t
  obtain ⟨c,rfl,l⟩ := three r
  intro p
  have q := sharpSound (named Δ U) ⟨v.1,trivial⟩ p
  rw [twoCode,twoCode]
  exact fun u => ⟨u.1,_,rfl,(matrix_bind pristine h g l.1).mpr ⟨q,l⟩⟩

end Real
end
end Rank.Gap.Check
