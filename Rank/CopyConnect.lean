import Rank.CopyForm

/-!
# Propositional state transitions after moving a block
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


theorem neg (b : s.stop ≤ r.top) (l : s.start < r.top) :
    (relocate r J a).negative U (atOffset a s) ↔ r.negative U s := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.negative,atOffset_tail,show (relocate r J a).p=J.p from rfl,
    v'.copy.first l,v'.form (s := s.tail) b]
  refine and_congr Iff.rfl (and_congr_right fun f => v'.flags l ?_)
  exact fun _ _ g => v'.flag (form_head (s := s.tail) b f) _ _ g

theorem arrow (b : s.start < r.top) (d : l.start < r.top)
    (t : Bool) {D : ℕ} (g : D ≤ U.level) :
    (relocate r J a).arrowState (atOffset a s) (atOffset a l) t D ↔
      r.arrowState s l t D := by
  rw [Region.arrowState,Region.arrowState,bothL,bothL]
  exact and_congr (v'.flag b _ _ g) (v'.flag d _ _ g)

theorem binary (b : s.stop ≤ r.top) (l : s.start < r.top) :
    (relocate r J a).binary U (atOffset a s) ↔ r.binary U s := by
  rw [Region.binary,Region.binary,atOffset_tail]
  apply v'.copy.split (s := s.tail) b
  intro k _ y
  let x : m.Pos := ⟨s.tail.start,k⟩
  let z : m.Pos := ⟨k,s.tail.stop⟩
  have t := y.trans b
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,show (relocate r J a).p=J.p from rfl,v'.copy.first l]
  rw [v'.form (s := x) t, v'.form (s := z) b]
  refine and_congr_right fun g => and_congr_right fun c =>
    or_congr (and_congr Iff.rfl (v'.flags l ?_)) (and_congr Iff.rfl (v'.flags l ?_))
  · exact fun t' _ e => v'.arrow (s := x) (l := z) (form_head t g) (form_head (s := z) b c) t' e
  intro t' i e
  exact and_congr (v'.arrow (s := x) (l := z) (form_head t g) (form_head (s := z) b c) _ e)
    (v'.arrow (s := z) (l := x) (form_head (s := z) b c) (form_head t g) _ e)


end Pane


end
end Rank.Engine

