import Rank.UnaryNames

/-!
# Guard diagrams including the actual MSP instruction
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


open Sharp.Syntax (Guard)
open Sharp.Syntax.GuardTests (Active Arg Unary Binary matchesE env)
open FragLengthGraph (lengthF)

theorem name_pos (f : x.isName) : 0 < size x := by
  obtain ⟨p,rfl⟩ := (FragWord.Word.name_iff (W h).ind x).mp f
  change 0 < size ((W h).R.ticks p ⋄ tag h .v)
  rw [cat,st]
  exact zero_lt_one.trans_le le_add_self

private theorem above (a : j ≤ i) (b : i ≠ j) : j+1 ≤ i :=
  step (lt_of_le_of_ne a (Ne.symm b))

theorem active (x : Text h) : Active x ↔ x.isName ∧ (size x = 1 ∨ 6 ≤ size x) := by
  unfold Active
  apply and_congr_right
  intro a
  have eq (j : ℕ) := (name_size a (FragWord.Word.var_name (W h).ind (W h).R j)).symm
  simp only [ne_eq,eq]
  rw [sw h (varWord 1),sw h (varWord 2),sw h (varWord 3),sw h (varWord 4)]
  change (size x ≠ (↑(2:ℕ) : m.X) ∧ size x ≠ (↑(3:ℕ) : m.X) ∧
    size x ≠ (↑(4:ℕ) : m.X) ∧ size x ≠ (↑(5:ℕ) : m.X)) ↔ _
  simp only [Nat.cast_ofNat]
  constructor
  · rintro ⟨b,c,d,e⟩
    rcases (pos_iff.mp (name_pos a)).eq_or_lt with l|l
    · exact .inl l.symm
    have p := above (show 2 ≤ size x by counting) b
    have q := above (show 3 ≤ size x by counting) c
    have u := above (show 4 ≤ size x by counting) d
    have t := above (show 5 ≤ size x by counting) e
    right; counting
  · rintro (l|l) <;> refine ⟨?_,?_,?_,?_⟩ <;> intro e <;> counting

theorem At.active (a : At w s x) : s.active w.code ↔ Active x := by
  read_terms [Span.active,Span.size,a.name,Print.active]
  apply and_congr_right
  intro _
  apply or_congr <;> constructor <;> intro d <;> counting [a.end_eq]

theorem At.input (a : At w s x) (b : At w t y) (p : y.isName) :
    s.inputName w.code t ↔ Arg y x := by
  rw [Span.inputName,bothL,a.active,lneg,Sharp.Syntax.GuardTests.Arg]
  exact and_congr_right (fun e => not_congr (a.eqName b e.1 p))

theorem At.matchesE (a : At w s x) (b : At w t y) (c : At w u z)
    {o : m.Pos} {g : Text h} (d : At w o g) (e : ModelSchema.Expr) :
    Span.expr w.code (Span.env s t u) e o ↔ matchesE x y z g e := by
  apply d.expr _ (env x y z)
  intro j
  match j with
  | 0 => exact a
  | 1 => exact b
  | _+2 => exact c

theorem At.guards1 (a : At w s x) (b : At w t y) (d : At w u z) :
    m.lang.any guards1 (fun e => Span.expr w.code (Span.env s t t) e u) ↔
    Unary lengthF x y z := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Blocks.Parser.guards1,a.matchesE b b d]
  rfl

theorem At.guards2 (a : At w s x) (b : At w t y) (c : At w u z)
    {o : m.Pos} {g : Text h} (d : At w o g) :
    m.lang.any guards2 (fun e => Span.expr w.code (Span.env s t u) e o) ↔
    Binary lengthF x y z g := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Blocks.Parser.guards2,a.matchesE b c d]
  rfl

theorem At.guard (d : At w u z) (a : At w s x) :
    u.guard w.code s ↔ Guard lengthF x z := by
  rw [Span.guard,bothL,a.active,Guard]
  apply and_congr_right
  intro ax
  rw [eitherL,a.matchesE a a d]
  apply or_congr Iff.rfl
  refine d.part_iff _ (fun y => Arg x y ∧ (Unary lengthF x y z ∨
    ∃ v, Sharp.Inside v z ∧ Arg x v ∧ Binary lengthF x y v z)) ?_
  intro t y _ b
  rw [bothL,b.input a ax.1,eitherL,a.guards1 b d]
  apply and_congr Iff.rfl
  apply or_congr Iff.rfl
  apply d.part_iff
  intro o v _ c
  rw [bothL,c.input a ax.1,a.guards2 b c d]


end
end Rank.Print

