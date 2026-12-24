import Rank.CopyGuard

/-!
# Distinct binders and absence of the reserved variable
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace Copy
variable (v' : Copy p q a n)
include v'


theorem proper (b : s.stop ≤ n) :
    Print.Bounds (atOffset a s) q ↔ Print.Bounds s p := by
  unfold Print.Bounds
  apply v'.split b
  intro i _ y
  apply v'.split (s := ⟨i,s.stop⟩) b
  intro j _ f
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,v'.name (s := ⟨s.start,i⟩) (y.trans b),v'.name (s := ⟨i,j⟩) (f.trans b),offset_width]

theorem distinct (b : s.stop ≤ n) :
    (atOffset a s).distinctBounds q ↔ s.distinctBounds p := by
  rw [Span.distinctBounds,Span.distinctBounds]
  change m.lang.window q (a+s.start) (a+s.stop)
    (fun i => m.lang.imp (m.lang.token q i .bd) (Print.Bounds ⟨i+1,a+s.stop⟩ q)) ↔
    m.lang.window p s.start s.stop
    (fun i => m.lang.imp (m.lang.token p i .bd) (Print.Bounds ⟨i+1,s.stop⟩ p))
  refine v'.window b ?_
  intro j _ g
  rw [limp,limp,v'.token (g.trans_le b),add_assoc]
  exact imp_congr_right fun _ => v'.proper (s := ⟨j+1,s.stop⟩) b

theorem absent (b : s.stop ≤ n) :
    (atOffset a s).noOne q ↔ s.noOne p := by
  unfold Span.noOne atOffset
  dsimp only
  apply v'.window b
  intro i _ h
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,add_assoc,add_lt_add_iff_left,v'.token (h.trans_le b)]
  refine imp_congr ?_ ?_
  · exact and_congr_right fun u => and_congr Iff.rfl (v'.token (lt_of_lt_of_le u b) _)
  apply v'.between (h.le.trans b)
  intro j _ e
  read_terms [add_assoc,add_right_inj,v'.token (e.trans_lt (h.trans_le b))]


end Copy


end
end Rank.Engine

