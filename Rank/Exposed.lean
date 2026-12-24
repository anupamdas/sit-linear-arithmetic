import Rank.Ink

/-!
# Transporting both premise searches
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

namespace Ink
variable (v' : Ink I J a n U)
include v'


theorem mp (e : r.toInput=I) (b : s.stop < n) (g : s.start < s.stop)
    (h : r.mp s) : (relocate r J a).mp (atOffset a s) := by
  subst I
  rw [Region.mp] at h ⊢
  have k := (g.trans b).le
  refine v'.earlier rfl k ?_ h
  intro t _ l m
  refine v'.earlier rfl k ?_ m
  intro u f r x
  have y := r.trans_le k
  rw [bothL] at x ⊢
  refine ⟨(v'.copy.first (f.trans y) _).mpr x.1,?_⟩
  rw [atOffset_tail]
  revert x
  intro z
  refine (iff_of_eq ?_).mpr z.2
  apply propext
  apply v'.copy.split (s := u.tail) y.le
  intro i _ d
  rw [bothL,bothL]
  exact and_congr (v'.copy.same_span (d.trans y.le) (l.le.trans k))
    (v'.copy.same_span (s := ⟨i,u.tail.stop⟩) y.le b.le)

theorem gen (e : r.toInput=I) (b : s.stop < n) (g : s.start < s.stop)
    (h : r.gen s) : (relocate r J a).gen (atOffset a s) := by
  subst I
  rw [Region.gen,bothL] at h ⊢
  rw [atOffset_tail]
  refine ⟨(v'.copy.first (g.trans b) _).mpr h.1,?_⟩
  have k := (g.trans b).le
  obtain ⟨i,_,l,z,f⟩ := (betweenL ..).mp h.2
  rw [bothL] at f
  apply (betweenL ..).mpr
  refine ⟨a+i,?_,?_,?_,(bothL ..).mpr ⟨?_,?_⟩⟩
  · change a+i ≤ m.R.len J.p
    exact (add_le_add_left (l.trans b.le) _).trans v'.copy.hi
  · exact add_le_add_left l _
  · exact add_le_add_left z _
  · exact (v'.copy.name (s := ⟨s.tail.start,i⟩) (l.trans b.le)).mpr f.1
  · refine v'.earlier rfl k ?_ f.2
    intro t _ e c
    exact (v'.copy.same_span (s := ⟨i,s.tail.stop⟩) b.le (e.le.trans k)).mpr c


end Ink


end
end Rank.Engine

