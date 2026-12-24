import Rank.Translate

/-!
# All eleven constructor equations on arbitrary internal input formulas
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}

namespace Plan
variable (p : Plan m)

theorem U_zero (hx : x.isName) :
    p.U (tok m .zero ⋄ x) = tok m .zero ⋄ (p.rename x) := by
  have h := p.translate (q := (Frame.mk .zero x (nil m) (nil m))) ⟨by dsimp only; decide,hx,rfl,rfl⟩
  rw [Frame.pr1] at h
  exact h

theorem U_eq (hx : x.isName) (hy : y.isName) :
    p.U (tok m .eq ⋄ x ⋄ y) = tok m .eq ⋄ (p.rename x) ⋄ (p.rename y) := by
  have h := p.translate (q := (Frame.mk .eq x y (nil m))) ⟨by dsimp only; decide,hx,hy,rfl⟩
  rw [Frame.pr2] at h
  exact h

theorem U_succ (hx : x.isName) (hy : y.isName) :
    p.U (tok m .succ ⋄ x ⋄ y) = tok m .succ ⋄ (p.rename x) ⋄ (p.rename y) := by
  have h := p.translate (q := (Frame.mk .succ x y (nil m))) ⟨by dsimp only; decide,hx,hy,rfl⟩
  rw [Frame.pr2] at h
  exact h

theorem U_le (hx : x.isName) (hy : y.isName) :
    p.U (tok m .le ⋄ x ⋄ y) = tok m .le ⋄ (p.rename x) ⋄ (p.rename y) := by
  have h := p.translate (q := (Frame.mk .le x y (nil m))) ⟨by dsimp only; decide,hx,hy,rfl⟩
  rw [Frame.pr2] at h
  exact h

theorem U_add (hx : x.isName) (hy : y.isName) (hz : z.isName) :
    p.U (tok m .add ⋄ x ⋄ y ⋄ z) = tok m .add ⋄ (p.rename x) ⋄ (p.rename y) ⋄ (p.rename z) := by
  have h := p.translate (q := (Frame.mk .add x y z)) ⟨by dsimp only; decide,hx,hy,hz⟩
  exact h

theorem U_mul (hx : x.isName) (hy : y.isName) (hz : z.isName) :
    p.U (tok m .mul ⋄ x ⋄ y ⋄ z) = tok m .mul ⋄ (p.rename x) ⋄ (p.rename y) ⋄ (p.rename z) := by
  have h := p.translate (q := (Frame.mk .mul x y z)) ⟨by dsimp only; decide,hx,hy,hz⟩
  exact h

theorem U_neg (hx : Formed x) :
    p.U (tok m .neg ⋄ x) = p.unary (tok m .neg ⋄ (p.U x)) := by
  have h := p.translate (q := (Frame.mk .neg x (nil m) (nil m))) ⟨by dsimp only; decide,hx,rfl,rfl⟩
  rw [Frame.pr1] at h
  exact h

theorem U_imp (hx : Formed x) (hy : Formed y) :
    p.U (tok m .imp ⋄ x ⋄ y) = p.pair .imp (p.U x) (p.U y) := by
  have h := p.translate (q := (Frame.mk .imp x y (nil m))) ⟨by dsimp only; decide,hx,hy,rfl⟩
  rw [Frame.pr2] at h
  exact h

theorem U_iff (hx : Formed x) (hy : Formed y) :
    p.U (tok m .iff ⋄ x ⋄ y) = p.pair .iff (p.U x) (p.U y) := by
  have h := p.translate (q := (Frame.mk .iff x y (nil m))) ⟨by dsimp only; decide,hx,hy,rfl⟩
  rw [Frame.pr2] at h
  exact h

theorem U_all (hx : x.isName) (hy : Formed y) :
    p.U (tok m .all ⋄ x ⋄ y) = p.unary (tok m .all ⋄ (p.rename x) ⋄ (p.U y)) := by
  have h := p.translate (q := (Frame.mk .all x y (nil m))) ⟨by dsimp only; decide,hx,hy,rfl⟩
  rw [Frame.pr2] at h
  exact h

theorem U_bd (hx : x.isName) (hy : y.isName) (hz : Formed z) :
    p.U (tok m .bd ⋄ x ⋄ y ⋄ z) = p.unary (tok m .bd ⋄ (p.rename x) ⋄ (p.rename y) ⋄ (p.U z)) := by
  have h := p.translate (q := (Frame.mk .bd x y z)) ⟨by dsimp only; decide,hx,hy,hz⟩
  exact h

end Plan

end
end Rank.Warp

