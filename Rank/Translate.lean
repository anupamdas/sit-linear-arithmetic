import Rank.Cost

/-!
# An internal, length-controlled translation of ordinary formulas
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


namespace Plan
variable (p : Plan m)
theorem act_ext {q : Frame m} {f g : T m → T m}
    (h : ∀ y, size y < size q.print → f y = g y) : p.act f q = p.act g q := by
  rcases q with ⟨d,x,y,z⟩
  obtain ⟨a,b,c⟩ := (Frame.mk d x y z).parts
  have t := h x a
  have u := h y b
  have v := h z c
  cases d <;> simp only [act,t,u,v]

theorem act_bound {q : Frame m} {f : T m → T m}
    (e : q.Valid) (h : ∀ y, size y < size q.print → size (f y) ≤ p.cost*size y) :
    size (p.act f q) ≤ p.cost*size q.print := by
  rcases q with ⟨d,x,y,z⟩
  obtain ⟨a,b,c⟩ := (Frame.mk d x y z).parts
  have t := h x a
  have u := h y b
  have v := h z c
  obtain ⟨_,i,j,k⟩ := e
  cases d with
  | neg => exact p.neg_price t y z
  | imp | iff => exact p.binary_price t u z _
  | all => exact p.all_price (x := x) i u z
  | bd => exact p.bd_price (x := x) (y := y) i j v
  | zero => exact p.first_price (x := x) i y z
  | add | mul => exact p.third_price (x := x) (y := y) (z := z) i j k _
  | _ => exact p.second_price (x := x) (y := y) i j z _

def rule : Rule m where
  step := p.compute
  cost := p.cost
  ext := by
    intro f g w e
    by_cases a : hasFrame w
    · obtain ⟨q,d,rfl,_⟩ := a
      rw [p.computed f d,p.computed g d]
      exact p.act_ext e
    rw [compute,compute,dif_neg a,dif_neg a]
  bound := by
    intro f w e
    by_cases a : hasFrame w
    · obtain ⟨q,d,rfl,_⟩ := a
      rw [p.computed f d]
      exact p.act_bound d e
    rw [compute,dif_neg a,se]
    exact nn _
  showStep := fun h g a b => p.compute_elem h g a b

def U := p.rule.solve

theorem U_size (x : T m) : size (p.U x) ≤ p.cost*size x :=
  p.rule.solution_bound _

theorem U_elem {A : Type} [Variables m A] [Boxed m A] {f : A → T m} (a : WD f) :
    WD (fun x => p.U (f x)) := p.rule.elementary a

theorem translate {q : Frame m} (h : q.Valid) : p.U q.print = p.act p.U q :=
  (p.rule.solves q.print).trans (p.computed p.U h)

end Plan

end
end Rank.Warp

