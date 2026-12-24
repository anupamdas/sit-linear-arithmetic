import Rank.CopyConnect

/-!
# Guarded and bounded quantifiers in a copied block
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


theorem bind (b : s.stop ≤ r.top) (l' : l.start < r.top) (f : l.stop ≤ r.top)
    (p : Bool) {D : ℕ} (g : D ≤ U.level) :
    (relocate r J a).bindState (atOffset a s) (atOffset a l) p D ↔
    r.bindState s l p D := by
  rw [Region.bindState,Region.bindState,bothL,bothL,atOffset_tail]
  refine and_congr (v'.copy.first l' _) (v'.copy.split (s := l.tail) f ?_)
  intro k _ y
  let x : m.Pos := ⟨l.tail.start,k⟩
  let z : m.Pos := ⟨k,l.tail.stop⟩
  have t := y.trans f
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,show (relocate r J a).p = J.p from rfl]
  rw [v'.form (s := x) t,v'.form (s := z) f,v'.copy.guard (s := x) t b]
  exact and_congr Iff.rfl (and_congr_right fun u =>
    and_congr Iff.rfl (v'.flag (form_head (s := z) f u) _ D g))

theorem quant (b : s.stop ≤ r.top) (l : s.start < r.top) :
    (relocate r J a).quantifier U (atOffset a s) ↔ r.quantifier U s := by
  rw [Region.quantifier,Region.quantifier,bothL,bothL,atOffset_tail]
  refine and_congr (v'.copy.first l _) (v'.copy.split (s := s.tail) b ?_)
  intro k _ y
  let x : m.Pos := ⟨s.tail.start,k⟩
  let z : m.Pos := ⟨k,s.tail.stop⟩
  have t := y.trans b
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,show (relocate r J a).p = J.p from rfl]
  rw [v'.copy.name (s := x) t,v'.form (s := z) b]
  refine and_congr Iff.rfl (and_congr_right fun u => v'.flags l ?_)
  exact fun p _ g => v'.bind (s := x) t (form_head (s := z) b u) b p g

theorem bound_state (b : e.start < r.top) (s l : m.Pos)
    (p : Bool) {D : ℕ} (g : D ≤ U.level) :
    (relocate r J a).boundState (atOffset a s) (atOffset a l) (atOffset a e) p D ↔
    r.boundState s l e p D := by
  unfold Region.boundState
  cases p <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split
    <;> first | rfl | (rw [bothL,bothL,offset_width]; exact and_congr Iff.rfl (v'.flag b _ _ (by omega)))

theorem bounded (b : s.stop ≤ r.top) (l : s.start < r.top) :
    (relocate r J a).bounded U (atOffset a s) ↔ r.bounded U s := by
  rw [Region.bounded,Region.bounded,bothL,bothL,atOffset_tail]
  refine and_congr (v'.copy.first l _) (v'.copy.split (s := s.tail) b ?_)
  intro k _ y
  apply v'.copy.split (s := ⟨k,s.tail.stop⟩) b
  intro j _ u
  let x : m.Pos := ⟨s.tail.start,k⟩
  let z : m.Pos := ⟨k,j⟩
  let e : m.Pos := ⟨j,s.tail.stop⟩
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,show (relocate r J a).p = J.p from rfl]
  rw [v'.copy.name (s := x) (y.trans b),v'.copy.name (s := z) (u.trans b),
    v'.form (s := e) b]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr_right fun f => v'.flags l ?_))
  exact fun p _ g => v'.bound_state (e := e) (form_head (s := e) b f) x z p g


end Pane


end
end Rank.Engine

