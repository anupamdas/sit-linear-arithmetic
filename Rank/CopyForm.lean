import Rank.CopySide

/-!
# Transporting formula structure and state planes
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

structure Pane (r : m.Page) (J : m.Source) (a : m.X) (U : Theory) : Prop where
  move : Movement r J a
  copy : Copy r.p J.p a r.top
  states : ∀ s k, k ≤ U.level → ∀ i, i < r.top →
    (Sharp.Bit m.R (J.state s k) (a+i) ↔ Sharp.Bit m.R (r.state s k) i)

theorem form_live (f : r.form s) : s.start < s.stop := by
  rw [Region.form,all_cons] at f
  exact f.1

namespace Pane
variable (v' : Pane r J a U)
include v'


theorem form (b : s.stop ≤ r.top) :
    (relocate r J a).form (atOffset a s) ↔ r.form s := by
  obtain ⟨i,j⟩ := s
  change j ≤ _ at b
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.form,show (relocate r J a).p=J.p from rfl,offset_live]
  refine and_congr_right fun f => and_congr (v'.copy.head
      ((show (12:m.X) ≤ 13 by norm_num).trans v'.move.original.big)
      ((show (12:m.X) ≤ 13 by norm_num).trans v'.move.setup.big)
      (lt_of_lt_of_le f b)) ?_
  refine and_congr (v'.move.balance _) ?_
  unfold atOffset
  dsimp only
  exact v'.copy.window b (fun _ _ _ => v'.move.balance _)

omit v' in
theorem form_head (b : s.stop ≤ r.top) (f : r.form s) : s.start < r.top :=
  lt_of_lt_of_le (show s.start < s.stop from form_live f) b

theorem flag (b : i < r.top) (s : Bool) (k : ℕ) (l : k ≤ U.level) :
    (relocate r J a).flag s k (a+i) ↔ r.flag s k i := v'.states _ _ l _ b

theorem flags (b : i < r.top) {F H : Bool → ℕ → Prop}
    (g : ∀ s k, k ≤ U.level → (H s k ↔ F s k)) :
    (relocate r J a).flags U (a+i) H ↔ r.flags U i F := by
  rw [Region.flags,Region.flags,allL,allL]
  refine forall_congr' fun k => imp_congr_right fun l => ?_
  have y := Nat.le_of_lt_succ (List.mem_range.mp l)
  rw [allL,allL]
  exact forall_congr' fun s => imp_congr_right fun _ =>
    iff_congr (v'.flag b s k y) (g s k y)

theorem blank (b : i < r.top) :
    (relocate r J a).blank U (a+i) ↔ r.blank U i :=
  v'.flags b (fun _ _ _ => Iff.rfl)

theorem matrix (b : s.stop ≤ r.top) :
    (relocate r J a).matrix U (atOffset a s) ↔ r.matrix U s := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.matrix,show (relocate r J a).p=J.p from rfl,v'.form b,
    v'.copy.distinct b,v'.copy.absent b]
  exact and_congr_right fun f => and_congr (v'.flag (form_head b f) _ _ le_rfl) Iff.rfl


end Pane


end
end Rank.Engine

