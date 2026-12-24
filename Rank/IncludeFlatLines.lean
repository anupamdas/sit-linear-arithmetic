import Rank.IncludeFlatMask

/-!
The earlier-premise test in a region starting at zero admits every
earlier line. Changing the mask therefore leaves both inference rules
unchanged. The directory comparisons use transport at offset zero.
-/
namespace Rank.Engine.FlatInclusion

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Channel}
  {i j k n q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s : m.Pos}



theorem fresh_start (h : r.b=0) (t : m.X) : (fresh r t).b=0 := by
  change 0+r.b=0
  rw [zero_add,h]

theorem local_access (h : r.b=0) (t : m.X) :
    (fresh r t).earlier = r.earlier := by
  funext i f
  unfold Region.earlier
  apply congrArg (m.lang.inside r.p i)
  funext j
  apply congrArg (m.lang.inside r.p j)
  funext k
  have a : m.lang.either (m.lang.le r.b k) (r.marks j) := by
    rw [eitherL,lle,h]
    exact .inl (nn _)
  have b : m.lang.either (m.lang.le (fresh r t).b k) ((fresh r t).marks j) := by
    rw [eitherL,lle,fresh_start h]
    exact .inl (nn _)
  rw [propext (iff_of_true b a)]
  rfl

theorem mp (h : r.b=0) (t : m.X) : (fresh r t).mp s = r.mp s := by
  rw [Region.mp,Region.mp,local_access h]
  rfl

theorem gen (h : r.b=0) (t : m.X) : (fresh r t).gen s = r.gen s := by
  simp only [Region.gen,local_access h]
  rfl

theorem at_zero (s : m.Pos) : atOffset 0 s = s := by
  cases s
  simp only [atOffset,zero_add]

variable (p : Pane r (paint r.toInput t) 0 U)
include p

theorem counts (i : m.X) : (fresh r t).count c i j ↔ r.count c i j := by
  simpa only [zero_add] using p.move.count (i := i) (x := j) (c := c)

theorem numbered (u : r.numbered s j) : (fresh r t).numbered s j := by
  rw [Region.numbered,all_cons,all_cons,all_cons,all_nil] at u ⊢
  exact ⟨u.1,(counts p _).mpr u.2.1,(counts p _).mpr u.2.2.1,trivial⟩

theorem checked (h : r.b=0) (e : s.stop < r.top) (l : s.start < s.stop)
    (u : r.checked U s) : (fresh r t).checked U s := by
  simp only [Region.checked,Language.allOf,Language.oneOf,Language.every,Language.any,
    List.foldr_cons,List.foldr_nil,id_eq,bothL,eitherL,trueL,falseL,and_true,or_false] at u ⊢
  rw [gen h,mp h]
  have x := p.parsed (s := s) e.le
  have y := p.blank e
  have z := p.axioms (s := s) e.le l.le
  rw [at_zero] at x z
  rw [zero_add] at y
  exact ⟨x.mpr u.1,y.mpr u.2.1,u.2.2.imp_left z.mpr⟩

theorem at_number (h : r.b=0) (u : r.atNumber U j) : (fresh r t).atNumber U j := by
  rw [Region.atNumber,betweenL] at u ⊢
  rw [fresh_top,fresh_start h,← h]
  obtain ⟨i,q,a,b,d⟩ := u
  obtain ⟨k,y,f⟩ := (inside p.copy.lo _).mp d
  obtain ⟨x,g⟩ := (bothL ..).mp f
  have z := x
  rw [Region.numbered,all_cons,Input.line,all_cons] at z
  exact ⟨i,q,a,b,(inside p.copy.lo _).mpr ⟨k,y,(bothL ..).mpr ⟨numbered p x,
    checked p h y z.1.1 g⟩⟩⟩

theorem lines (h : r.b=0) (u : r.lines U) : (fresh r t).lines U := by
  rw [Region.lines,up p.move.original.mroom] at u
  rw [Region.lines,up p.move.setup.mroom]
  obtain ⟨k,b,x⟩ := u
  refine ⟨k,b,?_⟩
  rw [all_cons,all_cons,all_cons,all_nil,before (b.trans p.move.original.mroom)] at x
  rw [all_cons,all_cons,all_cons,all_nil,before (b.trans p.move.setup.mroom),fresh_start h,← h]
  exact ⟨x.1,(counts p _).mpr x.2.1,fun j l => at_number p h (x.2.2.1 j l),trivial⟩

end
end Rank.Engine.FlatInclusion
