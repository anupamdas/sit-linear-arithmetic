import Pair.Tally
import Pair.Define

/-! Plug the two-tape graph directly into the balance parser. -/
namespace Rank.PairScan
open SIT SIT.Words SIT.Sharp Engine
noncomputable section

open SIT.Sharp.Uniform in
theorem read (ts : List Tok) {Γ : Ctx} {x : WFn Γ} (hx : WNum Γ x)
    {A : ∀ m, Γ.X m → m.D → Prop}
    (hA : ∀ {Δ : Ctx} {r : Proj Δ Γ}, Uniform.Ext Δ Γ r → ∀ {v : Fn Δ},
      Num Δ v → Uniform.Pred Δ (fun m y => A m (r m y) (v m y))) :
    Uniform.Pred Γ (fun m y => A m y (count ts m (x m y))) := by
  have g : Uniform.Pred Γ (fun s y => ∃ c, s.O.le c (s.h.size (x s y)) ∧
      Query ts s (x s y) c ∧ A s y c) := by
    apply hx.size.bind
    intro Δ r e v hv
    exact (value_def ts (hx.lift e) hv).and (hA e hv)
  apply g.congr
  intro s y
  constructor
  · rintro ⟨c,_,q,a⟩
    rwa [count_eq, ← (query_iff ts s _ c).mp q]
  · exact fun a => ⟨_,count_bound ts s _,count_spec ts s _,a⟩

def census : Grammar.Tallies where
  tally := count
  nil := by intro ts s; rw [count_eq]; exact Grammar.tallies.nil ts s
  cat := by intro ts s x y; simp only [count_eq]; exact Grammar.tallies.cat ts x y
  one := by intro ts s t; rw [count_eq]; exact Grammar.tallies.one ts s t
  ticks := by intro ts s x t e; rw [count_eq]; exact Grammar.tallies.ticks ts t e
  read := read

theorem tally_ext {x y : Grammar.Tallies} (e : x.tally = y.tally) : x = y := by
  cases x
  cases y
  cases e
  rfl

theorem census_eq : census = Grammar.tallies :=
  tally_ext (funext fun ts => funext fun s => funext fun w => count_eq ts s w)

end
end Rank.PairScan
