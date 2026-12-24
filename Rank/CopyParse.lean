import Rank.CopyBind

/-!
# Parsing a copied span without reconstructing a tape
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace Pane
variable (v' : Pane r J a U)
include v'


theorem atom (b : s.stop ≤ r.top) (l : s.start < r.top) :
    (relocate r J a).atom U (atOffset a s) ↔ r.atom U s := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.atom,show (relocate r J a).p=J.p from rfl,
    atOffset_tail,v'.copy.first l,v'.copy.name (s := s.tail) b]
  refine and_congr (v'.flags l (fun _ _ _ => Iff.rfl)) (or_congr Iff.rfl
    (or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)))
  · apply v'.copy.split (s := s.tail) b
    intro i _ y
    rw [v'.copy.name (s := ⟨s.tail.start,i⟩) (y.trans b),
      v'.copy.name (s := ⟨i,s.tail.stop⟩) b]
  · apply v'.copy.split (s := s.tail) b
    intro i _ y
    apply v'.copy.split (s := ⟨i,s.tail.stop⟩) b
    intro j _ z
    rw [v'.copy.name (s := ⟨s.tail.start,i⟩) (y.trans b),
      v'.copy.name (s := ⟨i,j⟩) (z.trans b),v'.copy.name (s := ⟨j,s.tail.stop⟩) b]

theorem typed (b : s.stop ≤ r.top) (l : s.start < r.top) :
    (relocate r J a).typed U (atOffset a s) ↔ r.typed U s := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.typed,v'.atom b l,v'.neg b l,v'.binary b l,v'.quant b l,v'.bounded b l]

theorem node (b : j ≤ r.top) (l : i < j) :
    (relocate r J a).node U (a+i) (a+j) ↔ r.node U i j := by
  have g : m.lang.num 12 ≤ (m.R.len r.p : m.X) :=
    (show (12:m.X) ≤ 13 by norm_num).trans v'.move.original.big
  have f : (12:m.X) ≤ m.R.len J.p := (show (12:m.X) ≤ 13 by norm_num).trans v'.move.setup.big
  have x := v'.copy.head (s := ⟨i,j⟩) g f (l.trans_le b)
  unfold atOffset at x
  read_terms [Region.node,show (relocate r J a).p=J.p from rfl,x,v'.blank (l.trans_le b)]
  refine and_congr (imp_congr_right fun _ => ?_) Iff.rfl
  apply v'.copy.between b
  intro k _ t
  exact and_congr (v'.form (s := ⟨i,k⟩) (t.trans b))
    (v'.typed (s := ⟨i,k⟩) (t.trans b) (l.trans_le b))

theorem parsed (b : s.stop ≤ r.top) :
    (relocate r J a).parsed U (atOffset a s) ↔ r.parsed U s := by
  rw [Region.parsed,Region.parsed,bothL,bothL,v'.form b]
  refine and_congr Iff.rfl ?_
  unfold atOffset
  dsimp only
  exact v'.copy.window b (fun _ _ t => v'.node b t)


end Pane


end
end Rank.Engine

