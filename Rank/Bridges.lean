import Rank.Shield

/-!
# Two finite bridges for modus ponens and generalization
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


namespace Job

theorem paired (a : D.Fine x) (b : D.Fine y)
    (g : ∀ {a b c d : T m}, Same D a b → Same D c d →
      Same D (tok m δ ⋄ a ⋄ c) (tok m δ ⋄ b ⋄ d)) :
    Same D (D.p.pair δ x y) (tok m δ ⋄ x ⋄ y) := by
  rw [Plan.pair]
  have t := D.cheap_tok δ
  split
  · exact g (.refl a) (.refl b)
  split
  · exact g (.refl a) (unpad (t.join a.2).close b)
  exact g (unpad t.close a) (unpad (.zero _) b)

theorem paired_imp (a : D.Fine x) (b : D.Fine y) :
    Same D (D.p.pair .imp x y) (im x y) :=
  paired a b (δ := .imp) (fun q e => q.imp e)

theorem paired_iff (a : D.Fine x) (b : D.Fine y) :
    Same D (D.p.pair .iff x y) (bi x y) :=
  paired a b (δ := .iff) (fun q e => q.iff e)

/-- The local bridge for a modus ponens. -/
theorem bridge_mp (a : Formed x) (b : Formed y)
    (u : size x ≤ D.n) (v : size y ≤ D.n) :
    Same D (D.p.U (im x y)) (im (D.p.U x) (D.p.U y)) := by
  rw [im,D.p.U_imp a b]
  exact paired_imp (D.translated a u) (D.translated b v)

/-- The local bridge for generalization. -/
theorem bridge_gen (a : x.isName) (b : Formed y)
    (u : size x ≤ D.n) (v : size y ≤ D.n) :
    Same D (D.p.U (al x y)) (al (D.p.rename x) (D.p.U y)) := by
  rw [al,D.p.U_all a b]
  exact unary ((D.translated b v).all (D.renamed a u))

end Job

end
end Rank.Warp

