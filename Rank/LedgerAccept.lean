import Rank.LedgerTypes
/-! # The finite structure validates the original proof rules -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {s : m.X} {d : Outside} {Γ : Frame}

open FragCheck.Pattern (Occurs)
variable [Engine.Wide m] {L : MarksOn m} {x y z a b g : T m} {ps fs : List Fm}
open Sharp.MatrixScan
open Sharp.Syntax (matrix_neg matrix_imp matrix_equiv matrix_bd matrix_all)


theorem labelled (n : nameLaw m L) (l : laws m L) (e : ∀ i, m.E (fun x => L i x))
    (u : Covers L x) (t : (lab m).ax x) :
    asks L x.code (fun _ => pack []) (queries .pind) := by
  apply asks_complete (ρ := fun _ => nil m) _ (fun _ => literal m []) _ guarded_pin t
  intro k a r test
  have v := u.part r
  refine ⟨v.root,?_⟩
  cases k with
  | name => exact (nameExact n v.root).mpr test
  | form => exact (label_words n l e test v).1
  | matrix => exact (label_words n l e test.1 v).2 test

theorem accepts_spec (L : MarksOn m) (t : spec ps fs m L)
    (e : ∀ i, m.E (fun x => L i x)) : Accepts L ps fs := by
  obtain ⟨n,l,q,p,r⟩ := t
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a h
    rw [show (Warp.std m a).code = (code a : m.X) from (literal m _).symm]
    exact p a h
  · intro a h
    rw [show (Warp.std m a).code = (code a : m.X) from (literal m _).symm]
    exact r a h
  · intro x u f a
    exact q _ u.root (label_words n l e f u).1 (labelled n l e u a)
  · intro x y a b f v i
    have j := (l _ a _ b _ a).2.2.1 i (label_words n l e f v).1
    rw [twoCode] at j
    exact j
  intro x y u a i
  have p := u.right.left.root
  have v := u.right.right.root
  have j := (l _ p _ v _ v).2.2.2 ((nameExact n p).mpr a) i
  rw [twoCode] at j
  exact j u.root

end
end Rank.Gap.Check

