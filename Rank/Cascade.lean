import Rank.Brief

/-!
# Accumulating a polynomial number of separately short implications
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m}


theorem Brief.series {f : m.X → T m} (h : Large s) (t : Tiny s n)
    (e : WD f) (form : ∀ i, i ≤ n → Formed (f i))
    (ini : Brief s (f 0)) (more : ∀ i, i < n → Brief s (im (f i) (f (i+1)))) :
    Brief s (f n) := by
  have l : WD (fun i => im (f i) (f (i+1))) :=
    (WD.fixed _).cat (e.cat (compose e.code ((Part.id m).term.add (Dfn.const _))))
  obtain ⟨b,g,v⟩ := uniform h l more
  obtain ⟨w,d,z⟩ := ini
  have q : m.E (fun i => Budget (size w+i*(2*b)) (f i)) :=
    WD.budget e ((Dfn.const _).add ((Part.id m).term.mul (Dfn.const _)))
  have u : Budget (size w+n*(2*b)) (f n) := by
    apply q.up (nn _)
    · rw [zero_mul,add_zero]
      exact ⟨w,le_rfl,z⟩
    intro j _ a y
    rw [add_mul,one_mul,← add_assoc]
    exact (v j a).mp y (form _ (step a))
  exact u.brief (d.add (t.mul (by rw [two_mul]; exact g.add g)))



end
end Rank.Gap

