import Rank.Stationary

/-!
# Explicit margins for shallow diagrams and their guard literals
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e r s : m.X} {A B : Fm} {δ : Tok}


/-- A standard allowance in units of the reserved name length. -/
structure Narrow (p : Plan m) (n : ℕ) (x y : T m) : Prop where
  good : Formed x
  fits : Band p.r ((n:m.X)*p.slack) y
  same : (n:m.X)*p.slack ≤ p.C → p.U x=y

namespace Narrow
open Sharp.Grammar
variable {p : Plan m} {v w : T m} {e f : ℕ}

theorem finish (h : Narrow p e x y) (u : e ≤ 100)
    (b : 100*p.slack ≤ p.C) : p.U x=y ∧ Band p.r p.C y := by
  have r : (e:m.X) ≤ 100 := by simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := m.X)).mpr u
  have l := (mul_le_mul_of_nonneg_right r (nn p.slack)).trans b
  exact ⟨h.same l,h.fits.weaken l⟩

theorem printed (b : (word A).length ≤ p.keep) : Narrow p 1 (std m A) (std m A) :=
  ⟨tallies.form_word _,.length _ (by
    rw [std,sw,Nat.cast_one,one_mul]
    exact (show ((word A).length:m.X) ≤ p.K from Nat.cast_le.mpr b).trans le_self_add),
    fun _ => p.fixed b⟩

theorem imp (a : Narrow p e x y) (b : Narrow p f v w) :
    Narrow p (1+e+f) (im x v) (im y w) := by
  let d : m.X := (((1+e+f:ℕ):m.X)*p.slack)
  have t : d = p.slack+(e:m.X)*p.slack+(f:m.X)*p.slack := by
    simp only [d,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have f1 : (e:m.X)*p.slack ≤ d := le_add_self.trans (le_self_add.trans t.ge)
  have f2 : (f:m.X)*p.slack ≤ d := le_add_self.trans t.ge
  have u : Band p.r d (im y w) := ((Band.tag _ _).join (a.fits.join b.fits)).weaken
    (by rw [t,add_assoc]; exact add_le_add_right p.floor _)
  refine ⟨tallies.form_imp a.good b.good,u,?_⟩
  intro l
  rw [im,p.U_imp a.good b.good,a.same (f1.trans l),b.same (f2.trans l)]
  exact p.small_pair (u.weaken l)

theorem neg (a : Narrow p e x y) : Narrow p (1+e) (ng x) (ng y) := by
  have u : Band p.r (((1+e:ℕ):m.X)*p.slack) (ng y) :=
    ((Band.tag _ _).join a.fits).weaken (by
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add_right p.floor _)
  refine ⟨tallies.form_neg a.good,u,?_⟩
  intro l
  have h := u.weaken l
  rw [Nat.cast_add,add_mul] at l
  rw [ng,p.U_neg a.good,a.same (le_add_self.trans l)]
  exact p.small_unary h

theorem all (s : z.isName) (a : Narrow p e x y) :
    Narrow p (1+(1+e)) (al z x) (al (p.rename z) y) := by
  have u : Band p.r (((1+(1+e):ℕ):m.X)*p.slack) (al (p.rename z) y) :=
    ((Band.tag _ _).join ((p.near_name z).join a.fits)).weaken (by
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add_right p.floor _)
  refine ⟨tallies.form_all s a.good,u,?_⟩
  intro l
  have h := u.weaken l
  simp only [Nat.cast_add,add_mul] at l
  rw [al,p.U_all s a.good,a.same (le_add_self.trans (le_add_self.trans l))]
  exact p.small_unary h

end Narrow

end
end Rank.Warp

