import Rank.RelativeProof

/-!
# Elementary induction with an allowance for citing previous lines
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


theorem Tiny.below (t : Tiny s x) (d : Large i) : x ≤ twoPow (s*i) := by
  obtain ⟨c,v⟩ := t
  exact ((le_twoPow ..).mp (v.trans (mul_le_mul_of_nonneg_left (d c).le (nn _)))).le

theorem Brief.bySteps {f : m.X → T m} (h : Large s) (u : Tiny s n) (e : WD f)
    (b : Brief s (f 0)) (a : ∀ j, j < n → After s (f j) (f (j+1))) :
    Brief s (f n) := by
  let cap := fun t (i : m.X) => (i+1)*twoPow (s*t)
  have o : m.E (fun i => Budget (cap i n) (f n)) :=
    WD.budget (WD.fixed _) ((Dfn.const _).mul ((Dfn.const s).mul (Part.id m).term).twoPow)
  have y : ∀ d, Large d → Budget (cap d n) (f n) := by
    intro d l
    have r : m.E (fun i => Budget (cap d i) (f i)) :=
      WD.budget e (((Part.id _).term.add (.const 1)).mul (.const _))
    apply r.up (nn _)
    · obtain ⟨w,c,p⟩ := b
      dsimp only [cap]; rw [zero_add,one_mul]
      exact ⟨_,c.below l,p⟩
    intro j _ v k
    obtain ⟨w,t,z⟩ := k
    obtain ⟨p,g,q⟩ := a _ v w z.1 (conclusion z)
    refine ⟨w ⋄ p,?_,q⟩
    dsimp only [cap]; rw [cat,add_mul,one_mul]
    exact add_le_add t (g.below l)
  obtain ⟨d,g⟩ := underspill o h y
  exact g.brief ((u.add (tiny_one h)).mul (tiny_exp h _))

theorem Brief.bits {f : m.X → T m} (h : Large s) (t : Fits s n) (e : WD f)
    (ini : Brief s (f 0)) (more : ∀ i, i ≤ n → i ≠ 0 →
      After s (f (m.R.half i)) (f i)) : Brief s (f n) := by
  have j : m.Dfn (high n) := (Dfn.const _).msp ((Dfn.const _).cutSub (Part.id m).term)
  rw [← high_last n]
  refine bySteps (f := fun i => f (high n i)) h t (compose e.code j)
    (by dsimp only; rw [high_zero]; exact ini) ?_
  intro i l
  obtain ⟨r,b⟩ := high_next l
  dsimp only; rw [r]
  exact more _ (high_le ..) b


end
end Rank.Gap

