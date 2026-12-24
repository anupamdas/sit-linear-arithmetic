import Rank.Exposed

/-!
# The line-numbered verification moves with the original witness
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {r : m.Page} {I J : m.Source} {c : Blocks.Plain.Channel} {a b d i j k n p q t u v w x y z : m.X} {σ : ℕ → m.X} {U : Theory} {s l e : m.Pos} {δ : Tok} {ρ : ℕ → m.Pos}


open Blocks.Plain SIT.Words

theorem outside (f : Coincide t u 0 (32*a) (32*n)) (l : r.top ≤ n) :
    Coincide t u r.base (32*a+r.base) (32*r.m) := by
  rw [top] at l
  simpa only [zero_add] using f.cut (show r.base+32*r.m ≤ 32*n by rw [base]; counting)

namespace Ink
variable (v' : Ink I J a n U)
include v'


theorem pane (s : Setup r) (c : Clean r) (e : r.toInput = I) (l : r.top ≤ n) :
    Pane r J a U := by
  subst I
  have b := v'.copy
  refine ⟨⟨s,c,by counting [v'.room],fun i g => b.digits i (g.trans_le l),
    fun z => outside (v'.rows z) l,fun z => outside (v'.groups z) l,
    fun z => outside (v'.pages z) l⟩,⟨l.trans b.lo,
      (add_le_add_left l _).trans b.hi,fun i g => b.legal i (g.trans_le l),
      fun i g => b.digits i (g.trans_le l)⟩,fun z k f i h => v'.states z k f i (h.trans_le l)⟩

theorem checked (e : r.toInput = I) (l : r.top ≤ n) (g : Pane r J a U)
    (b : s.stop < r.top) (d : s.start < s.stop)
    (h : r.checked U s) : (relocate r J a).checked U (atOffset a s) := by
  simp only [Region.checked,Language.allOf,Language.oneOf,Language.every,Language.any,List.foldr_cons,List.foldr_nil,id_eq,bothL,eitherL,trueL,falseL,and_true,or_false] at h ⊢
  refine ⟨(g.parsed b.le).mpr h.1,(g.blank b).mpr h.2.1,?_⟩
  exact h.2.2.imp ((g.axioms b.le d.le).mpr)
    (Or.imp (v'.gen e (b.trans_le l) d) (v'.mp e (b.trans_le l) d))

theorem numbered (e : r.toInput = I) (l : r.top ≤ n) (g : Pane r J a U)
    (b : s.stop < r.top) (f : r.numbered s j) :
    (relocate r J a).numbered (atOffset a s) j := by
  subst I
  rw [Region.numbered,all_cons,all_cons,all_cons,all_nil] at f ⊢
  refine ⟨v'.line (b.trans_le l) f.1,?_,(g.move.count).mpr f.2.2.1,trivial⟩
  change (relocate r J a).count .line (a+s.stop+1) j
  rw [add_assoc,g.move.count]
  exact f.2.1

theorem atNumber (e : r.toInput = I) (l : r.top ≤ n) (g : Pane r J a U)
    (f : r.atNumber U j) : (relocate r J a).atNumber U j := by
  have x : r.top ≤ m.R.len r.p := g.copy.lo
  have z : (relocate r J a).top = a+r.top := add_assoc ..
  have y : (relocate r J a).top ≤ m.R.len (relocate r J a).p := z.le.trans g.copy.hi
  rw [Region.atNumber,betweenL] at f ⊢
  obtain ⟨i,_,hi,p,d⟩ := f
  obtain ⟨k,hk,t⟩ := (inside x _).mp d
  obtain ⟨w,m⟩ := (bothL ..).mp t
  have b := w
  rw [Region.numbered,all_cons,Input.line,all_cons] at b
  have u : i < k := b.1.1
  refine ⟨a+i,(add_le_add_left hi _).trans g.copy.hi,(add_le_add_left hi _).trans z.ge,
    add_le_add_left p _,(inside y _).mpr ⟨a+k,(add_lt_add_left hk _).trans_eq z.symm,
      (bothL ..).mpr ⟨v'.numbered (s := ⟨i,k⟩) e l g hk w,?_⟩⟩⟩
  exact v'.checked (s := ⟨i,k⟩) e l g hk u m

theorem lines (e : r.toInput = I) (l : r.top ≤ n) (g : Pane r J a U)
    (f : r.lines U) : (relocate r J a).lines U := by
  rw [Region.lines,up g.move.original.mroom] at f
  rw [Region.lines,up g.move.setup.mroom]
  obtain ⟨k,h,t⟩ := f
  refine ⟨k,h,?_⟩
  rw [all_cons,all_cons,all_cons,all_nil,before (h.trans g.move.original.mroom)] at t
  rw [all_cons,all_cons,all_cons,all_nil,before (h.trans g.move.setup.mroom)]
  exact ⟨t.1,g.move.count.mpr t.2.1,fun _ b => v'.atNumber e l g (t.2.2.1 _ b),trivial⟩


end Ink


end
end Rank.Engine

