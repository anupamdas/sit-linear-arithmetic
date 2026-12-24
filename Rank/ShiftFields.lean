import Rank.ShiftTotals

/-!
# Moving the two suffix levels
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


omit v' in
theorem pos_eq (r : m.Page) (J : m.Source) (a i : m.X) :
    (relocate r J a).place i = 32*a+r.place i := by
  rw [place,origin,place,add_assoc]

theorem field (f : Coincide t u r.base (32*a+r.base) (32*r.m)) (b : i ≤ r.m) :
    (relocate r J a).cell u i x ↔ r.cell t i x := by
  rw [v'.setup.cell_iff,v'.original.cell_iff,pos_eq]
  refine and_congr Iff.rfl ?_
  apply f.later
  · rw [place]; exact le_self_add
  change r.place i+r.width ≤ _
  counting [v'.original.place_bound b,nn r.m]

theorem next_group :
    (relocate r J a).nextGroup c i x ↔ r.nextGroup c i x := by
  rw [v'.setup.nextGroup,v'.original.nextGroup]
  refine and_congr Iff.rfl ?_
  change (¬ (r.m ≤ i+r.group ∨ Mult r.page (i+r.group)) → _) ↔ _
  exact imp_congr_right fun g => v'.field (v'.groups c) (le_of_not_ge (fun t => g (.inl t)))

theorem next_page :
    (relocate r J a).nextPage c i x ↔ r.nextPage c i x := by
  rw [Setup.nextPage,Setup.nextPage]
  refine and_congr Iff.rfl ?_
  change (i+r.page < r.m → _) ↔ _
  exact imp_congr_right fun g => v'.field (v'.pages c) g.le

theorem group_ok (b : i ≤ r.m) :
    (relocate r J a).groupOK c i ↔ r.groupOK c i := by
  rw [v'.setup.groupOK,v'.original.groupOK]
  simp only [v'.groupPrefix,v'.next_group,
    show (relocate r J a).groups c = J.groups c from rfl,v'.field (v'.groups c) b]
  rfl

theorem page_ok (b : i ≤ r.m) :
    (relocate r J a).pageOK c i ↔ r.pageOK c i := by
  rw [v'.setup.pageOK,v'.original.pageOK]
  simp only [v'.next_page,show (relocate r J a).groups c = J.groups c from rfl,
    show (relocate r J a).pages c = J.pages c from rfl,
    v'.field (v'.groups c) b,v'.field (v'.pages c) b]
  rfl

theorem level (f : Coincide t u r.base (32*a+r.base) (32*r.m)) (p : 0 < d)
    {check other : m.X → Prop} (b : ∀ i, i ≤ r.m → (other i ↔ check i))
    (l : r.levelOK t d check) : (relocate r J a).levelOK u d other := by
  obtain ⟨e,z⟩ := (v'.original.level p _).mp l
  refine (v'.setup.level p _).mpr ⟨fun i g => (b i g.1.le).mpr (e i g),?_⟩
  intro j x y q
  rw [origin] at x
  rw [finish] at y
  obtain ⟨i,rfl⟩ := diff (le_self_add.trans x)
  have g := (add_le_add_iff_left _).mp x
  have h := (add_lt_add_iff_left _).mp y
  have v := f.earlier g (by rw [stop] at h; rw [base]; counting) q
  obtain ⟨w,r',t',j'⟩ := z i g h v
  exact ⟨w,r',by rw [pos_eq]; exact add_le_add_left t' _,
    by rw [pos_eq,add_assoc]; exact add_lt_add_left j' _⟩

theorem counters (e : ∀ c, r.counters c) (c : Channel) : (relocate r J a).counters c := by
  obtain ⟨t,g,b⟩ := counters_iff.mp (e c)
  exact counters_iff.mpr ⟨v'.table c t,
    v'.level (v'.groups c) v'.original.gp (fun _ h => v'.group_ok h) g,
    v'.level (v'.pages c) v'.original.pp (fun _ h => v'.page_ok h) b⟩


end Movement


end
end Rank.Engine

