import Rank.Assigned
import Blocks.Flat

/-!
Insert the final separator bit using only a length boundary available
in the polynomial-induction model. The printed input and every rank
and state tape are left unchanged.
-/
namespace Rank.Engine.FlatInclusion

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Channel}
  {i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s : m.Pos}



theorem singleton (g : Small i) :
    ∃ t, m.R.len t ≤ i+1 ∧ ∀ j, j < i+1 → (Sharp.Bit m.R t j ↔ j=i) := by
  obtain ⟨t,l,p,q⟩ := glue (t := 0) g (by rw [lzero]; exact nn _) 1
  have one : m.R.len 1 = 1 := m.basic.len_one
  rw [one] at l
  refine ⟨t,l,?_⟩
  intro j u
  rcases (next_iff.mp u).eq_or_lt with rfl | e
  · have a := q 0 ((length_small t).mono (nn _))
    rw [add_zero] at a
    refine iff_of_true (a.mpr ?_) rfl
    rw [test_bit,msp0,zero_add,cut one.le,mul_zero,zero_add]
  rw [p _ e]
  exact iff_of_false (fun h => by have k := bit_limit h; rw [lzero] at k; exact k (nn _)) e.ne

def paint (I : m.Source) (t : m.X) : m.Source :=
  ⟨I.p,I.a,fun i => if i = 0 then t else I.tapes i⟩

theorem same_table (I : m.Source) (t : m.X) (c : Channel) :
    (paint I t).table c = I.table c :=
  if_neg (by omega : 1+3*channelID c ≠ 0)

theorem same_groups (I : m.Source) (t : m.X) (c : Channel) :
    (paint I t).groups c = I.groups c :=
  if_neg (by omega : 2+3*channelID c ≠ 0)

theorem same_pages (I : m.Source) (t : m.X) (c : Channel) :
    (paint I t).pages c = I.pages c :=
  if_neg (by omega : 3+3*channelID c ≠ 0)

theorem same_state (I : m.Source) (t : m.X) (a : Bool) (k : ℕ) :
    (paint I t).state a k = I.state a k :=
  if_neg (by omega : 13+2*k+(!a).toNat ≠ 0)

theorem preserve (g : Bundle I U n) (l : m.R.len t ≤ n) : Bundle (paint I t) U n := by
  refine ⟨g.len,g.big,⟨l,?_,?_,?_,?_⟩,g.good⟩
  · intro c; rw [same_table]; exact g.limits.rows c
  · intro c; rw [same_groups]; exact g.limits.groups c
  · intro c; rw [same_pages]; exact g.limits.pages c
  intro a k h; rw [same_state]; exact g.limits.states a k h

abbrev fresh (r : m.Page) (t : m.X) := relocate r (paint r.toInput t) 0

theorem fresh_top (r : m.Page) (t : m.X) : (fresh r t).top = r.top := by
  change 0+r.b+r.m = r.b+r.m
  rw [zero_add]

theorem pane (g : Bundle r.toInput U r.top) (a : Setup r) (t : m.X) :
    Pane r (paint r.toInput t) 0 U := by
  have d : ∀ i, i < r.top → ∀ v, m.lang.nibble r.p i v ↔
      m.lang.nibble (paint r.toInput t).p (0+i) v :=
    fun i _ v => by rw [zero_add]; exact Iff.rfl
  refine ⟨⟨a,g.clean rfl le_rfl,?_,d,?_,?_,?_⟩,
    ⟨g.low,?_,?_,d⟩,?_⟩
  · rw [zero_add]; exact a.room
  · intro c; rw [same_table,mul_zero,zero_add]; exact fun _ _ => Iff.rfl
  · intro c; rw [same_groups,mul_zero,zero_add]; exact fun _ _ => Iff.rfl
  · intro c; rw [same_pages,mul_zero,zero_add]; exact fun _ _ => Iff.rfl
  · rw [zero_add]; exact g.low
  · intro i u
    obtain ⟨v,_,x⟩ := g.good i u
    exact ⟨v,x⟩
  intro s k _ i _
  rw [same_state,zero_add]

end
end Rank.Engine.FlatInclusion
