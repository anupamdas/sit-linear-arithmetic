import Rank.ShiftFields

/-!
# Reading a counter in the translated block
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos}


open Blocks.Plain

namespace Movement
variable (v' : Movement r J a)
include v'


theorem grid (b : j ≤ r.m) (q : 0 < d) :
    m.lang.gridPoint (relocate r J a).p i d j ↔ m.lang.gridPoint r.p i d j := by
  rw [floor_iff (b.trans v'.setup.mroom) q,floor_iff (b.trans v'.original.mroom) q]

theorem counter (b : i ≤ r.m) :
    (relocate r J a).counter c i x ↔ r.counter c i x := by
  rw [v'.setup.counter b,v'.original.counter b]
  refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun j =>
    and_congr_right fun jl => exists_congr fun k => and_congr_right fun kl => ?_))
  simp only [show (relocate r J a).group=r.group from rfl,
    show (relocate r J a).page=r.page from rfl,
    show (relocate r J a).groups c = J.groups c from rfl,
    v'.field (v'.groups c) (jl.trans b),v'.next_page,v'.groupPrefix,
    v'.grid (jl.trans b) v'.original.gp,v'.grid (kl.trans b) v'.original.pp]
  rfl

theorem count :
    (relocate r J a).count c (a+i) x ↔ r.count c i x := by
  rw [Region.count,Region.count,up v'.setup.mroom,up v'.original.mroom]
  refine exists_congr fun j => ?_
  change (j ≤ r.m ∧ _) ↔ _
  refine and_congr_right fun b => ?_
  rw [bothL,bothL,v'.counter b]
  change (a+r.b+j=a+i ∧ _) ↔ (r.b+j=i ∧ _)
  rw [add_assoc,add_right_inj]

theorem diff_count :
    (relocate r J a).diff c (a+i) (a+j) x ↔ r.diff c i j x := by
  read_terms [Region.diff,up v'.setup.mroom,up v'.original.mroom,v'.count]
  rfl

theorem balance (f : m.X → m.X → Prop) :
    (relocate r J a).balance ⟨a+i,a+j⟩ f ↔ r.balance ⟨i,j⟩ f := by
  read_terms [Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,Region.balance,up v'.setup.mroom,up v'.original.mroom,v'.diff_count]
  rfl


end Movement


end
end Rank.Engine

