import Rank.StockPositive

/-! Extract the encoded sets with elementary membership in either argument. -/
namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable {m : Engine} {Γ : Frame} {s : m.X}

open Rank.Print Form

variable [Engine.Wide m]

theorem shelfDefined {x l : m.X → m.X} (a : m.Dfn x) (b : m.Dfn l) (n w z : m.X) :
    m.E (fun y => onShelf n w z (l y) (x y)) := by
  unfold onShelf key flagAt
  simp only [entry_cell]
  apply Dfn.ex (Dfn.const n)
  have i : m.Dfn (fun r : m.X × m.X => r.2) := (Part.id m).snd.term
  exact ((cell_elem (.const z) (.const w) (i.add i)).eq a.lift).and
    ((cell_elem (.const z) (.const w) ((i.add i).add (.const 1))).eq b.lift)

theorem lowPower_exact {t i : m.X} (a : i ≤ m.R.len t) : lowPower t i = twoPow i := by
  rw [lowPower,maxLow_base a,twoPow]

omit [Engine.Wide m] in
theorem supplied_change {s b : m.X} {f g : m.X → m.X} {P : Signal}
    (a : supplied P s b f) (h : ∀ i, i ≤ s*s → f i = g i) : supplied P s b g := by
  intro seed l
  obtain ⟨z,u,q,t,p,v,o,r,k,d,e,y⟩ := a seed l
  refine ⟨z,u,q,t,p,v,o,?_,k,d,e,?_⟩
  · intro j b
    rw [← h j b.le]
    exact r _ b
  intro x b
  obtain ⟨w,z⟩ := y _ b
  refine ⟨w,?_⟩
  intro i j l f
  rw [← h j f]
  exact z i j l f

theorem stockOfFreight {P : Signal} (e : freight P m s) : Stock P s := by
  obtain ⟨t,_,a,b,f,q⟩ := e
  have v := supplied_change (g := twoPow) q (fun _ u => lowPower_exact (u.trans a))
  rw [lowPower_exact b] at f
  intro seed h
  obtain ⟨z,_,p,_,u,c⟩ := v seed (h.trans_eq f.symm)
  refine ⟨_,u,fun i => shelfDefined (Part.id m).term (.const (i:m.X)) _ _ _,
    onShelf (room (m.R.len t)) (s*s+20) z,
    fun x => shelfDefined (.const x) (Part.id m).term _ _ _,?_⟩
  obtain ⟨w,r⟩ := c
  exact ⟨fun x l => w x (l.trans_eq f.symm),r⟩

end
end Rank.Gap.Check
