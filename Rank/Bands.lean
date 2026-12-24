import Rank.DigitJoin

/-!
# Allocation of the actual tapes in the lower theory
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

def capacity (n : m.X) (j : ℕ) := if j=0 ∨ 13 ≤ j then n else 32*n

theorem capacity_add (n k : m.X) (j : ℕ) : capacity (n+k) j = capacity n j + capacity k j := by
  unfold capacity
  split
  · rfl
  exact mul_add ..

theorem capacity_le (n : m.X) (j : ℕ) : capacity n j ≤ 32*n := by
  unfold capacity
  split <;> counting [nn n]

theorem capacity_state (n : m.X) (s : Bool) (k : ℕ) :
    capacity n (13+2*k+(!s).toNat) = n := if_pos (.inr (by omega))

theorem capacity_row (n : m.X) (c : Channel) :
    capacity n (1+3*channelID c) = 32*n := by cases c <;> rfl
theorem capacity_group (n : m.X) (c : Channel) :
    capacity n (2+3*channelID c) = 32*n := by cases c <;> rfl
theorem capacity_page (n : m.X) (c : Channel) :
    capacity n (3+3*channelID c) = 32*n := by cases c <;> rfl

theorem Limits.get (g : Limits I U n) (j : ℕ) (l : j < U.count) :
    m.R.len (I.tapes j) ≤ capacity n j := by
  match j with
  | 0 => exact g.mask
  | 1 => exact g.rows .branch
  | 2 => exact g.groups .branch
  | 3 => exact g.pages .branch
  | 4 => exact g.rows .extra
  | 5 => exact g.groups .extra
  | 6 => exact g.pages .extra
  | 7 => exact g.rows .leaf
  | 8 => exact g.groups .leaf
  | 9 => exact g.pages .leaf
  | 10 => exact g.rows .line
  | 11 => exact g.groups .line
  | 12 => exact g.pages .line
  | i+13 =>
    unfold Theory.count at l
    rw [capacity,if_pos (.inr (by omega : 13 ≤ i+13))]
    have z := g.states (i%2 == 0) (i/2) (by omega)
    rw [Input.state,show 13+2*(i/2)+(!(i%2 == 0)).toNat=i+13 by
      have y : i%2=0 ∨ i%2=1 := by omega
      rcases y with e|e <;> rw [e] <;> simp <;> omega] at z
    exact z

theorem Limits.of_get (g : ∀ j, j < U.count → m.R.len (I.tapes j) ≤ capacity n j) :
    Limits I U n := by
  refine ⟨g 0 (by simp [Theory.count]),?_,?_,?_,?_⟩
  · intro c
    rw [Input.table,← capacity_row n c]
    exact g _ (by have := Input.table_below U c; omega)
  · intro c
    rw [Input.groups,← capacity_group n c]
    exact g _ (by have := Input.table_below U c; omega)
  · intro c
    rw [Input.pages,← capacity_page n c]
    exact g _ (Input.table_below U c)
  · intro s k d
    rw [Input.state,← capacity_state n s k]
    exact g _ (Input.state_below U s k d)

theorem Bundle.cap (c : Bundle I U n) :
    32*n < m.R.len (m.R.eval (Blocks.pair I.p I.a) Blocks.tapeCap) := by
  have h : 0 < I.p := lreflect (by rw [lzero,c.len]; counting [c.big])
  have t := mul_pos h h
  have u := mul_pos t t
  let x := I.p
  change 32*n < m.R.len (x*x*(x*x)*(x*x*(x*x)))
  unfold x
  counting [c.len,lprod_lower h h,lprod_lower t t,lprod_lower u u]


end
end Rank.Engine

