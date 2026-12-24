import Rank.PropSteps

/-!
# Two-way ordinary derivations and their congruence operations
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok} {D : Job m}


structure Same (D : Job m) (x y : T m) : Prop where
  left : D.Fine x
  right : D.Fine y
  forward : D.Paid (im x y)
  backward : D.Paid (im y x)

namespace Same
open Stmt

theorem flip (a : Same D x y) : Same D y x := ⟨a.right,a.left,a.backward,a.forward⟩

theorem take (a : Same D x y) (g : D.Paid x) : D.Paid y :=
  a.forward.mp g a.right

def X (a : Same D x y) : Stmt D := ⟨x,a.left⟩
def Y (a : Same D x y) : Stmt D := ⟨y,a.right⟩

theorem f (a : Same D x y) : Pr (a.X.imp a.Y) := a.forward
theorem g (a : Same D x y) : Pr (a.Y.imp a.X) := a.backward

theorem steps (A B : Stmt D) (h : Pr (A.imp B)) (k : Pr (B.imp A)) :
    Same D A.val B.val := ⟨A.ok,B.ok,h,k⟩

theorem refl (a : D.Fine x) : Same D x x :=
  ⟨a,a,identity (⟨_,a⟩ : Stmt D),identity (⟨_,a⟩ : Stmt D)⟩

theorem trans (a : Same D x y) (b : Same D y z) : Same D x z :=
  ⟨a.left,b.right,chain a.f b.f,chain b.g a.g⟩

theorem imp (a : Same D x y) (b : Same D u v) : Same D (im x u) (im y v) :=
  steps (a.X.imp b.X) (a.Y.imp b.Y) (transport a.g b.f) (transport a.f b.g)

theorem iff (a : Same D x y) (b : Same D u v) : Same D (bi x u) (bi y v) :=
  steps (a.X.andIff b.X) (a.Y.andIff b.Y) (iCong a.g b.f a.f b.g) (iCong a.f b.g a.g b.f)

theorem neg (a : Same D x y) : Same D (ng x) (ng y) :=
  steps a.X.neg a.Y.neg (mp (cp a.Y a.X) a.g) (mp (cp a.X a.Y) a.f)

theorem all (a : Same D x y) (s : D.Name u) : Same D (al u x) (al u y) :=
  steps (Stmt.all s a.X) (Stmt.all s a.Y) (mp (dist s a.X a.Y) (gen s a.f))
    (mp (dist s a.Y a.X) (gen s a.g))

theorem wrap (a : D.Fine x) (s : D.Paid u) : Same D (im u x) x := by
  let A : Stmt D := ⟨x,a⟩
  let B : Stmt D := ⟨u,s.fine⟩
  exact steps (B.imp A) A (detach (X := B) A s) (k A B)

end Same

end
end Rank.Warp

