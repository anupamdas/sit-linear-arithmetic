import Rank.ExactPages

/-!
# Measuring costs at an arbitrary nonstandard logarithmic scale
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m}


omit [Engine.Wide m] in
def Tiny (s x : m.X) := ∃ c : ℕ, m.R.len x ≤ s*(c:m.X)
def Fits (s x : m.X) := Tiny s (m.R.len x)

omit [Engine.Wide m] in
theorem Tiny.mono (e : Tiny s y) (h : x ≤ y) : Tiny s x :=
  let ⟨i,p⟩ := e
  ⟨i,(lmono h).trans p⟩

omit [Engine.Wide m] in
theorem Tiny.small (_h : Large s) (e : x ≤ s) : Tiny s x :=
  ⟨1,by rw [Nat.cast_one,mul_one]; exact (lle_self _).trans e⟩

omit [Engine.Wide m] in
theorem tiny_nat (h : Large s) (i : ℕ) : Tiny s (i:m.X) := Tiny.small h (h i).le

omit [Engine.Wide m] in
theorem tiny_one (h : Large s) : Tiny s 1 := by simpa only [Nat.cast_one] using tiny_nat h 1
omit [Engine.Wide m] in
theorem tiny_zero (s : m.X) : Tiny s 0 := ⟨0,by rw [lzero]; exact nn _⟩
omit [Engine.Wide m] in
theorem tiny_scale (h : Large s) : Tiny s s := Tiny.small h le_rfl

omit [Engine.Wide m] in
theorem Tiny.mul (e : Tiny s x) (f : Tiny s y) : Tiny s (x*y) := by
  obtain ⟨i,p⟩ := e
  obtain ⟨j,q⟩ := f
  refine ⟨i+j,?_⟩
  rw [Nat.cast_add,mul_add]
  exact (lprod _ _).trans (add_le_add p q)

theorem Tiny.add (e : Tiny s x) (f : Tiny s y) : Tiny s (x+y) := by
  obtain ⟨i,p⟩ := e
  obtain ⟨j,q⟩ := f
  by_cases b : s=0
  · subst s
    rw [zero_mul] at p q
    have z := (le_twoPow ..).mp p
    have k := (le_twoPow ..).mp q
    rw [twoPow_zero] at z k
    exact (tiny_zero _).mono (by counting)
  have hs := pos_iff.mp (lt_of_le_of_ne (nn s) (Ne.symm b))
  refine ⟨i+j+1,?_⟩
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,mul_add,mul_add,mul_one]
  have u := (le_twoPow ..).mp (p.trans (le_self_add : s*(i:m.X) ≤ s*i+s*j))
  have v := (le_twoPow ..).mp (q.trans (le_add_self : s*(j:m.X) ≤ s*i+s*j))
  apply le_trans _ (add_le_add_left hs _)
  rw [le_twoPow,twoPow_succ,two_mul]
  exact add_lt_add u v

theorem Tiny.tower (h : Tiny s x) (e : Large s) : Fits s (twoPow x) := by
  rw [Fits,twoPow_len]
  exact h.add (tiny_one e)

omit [Engine.Wide m] in
theorem Tiny.fits (e : Tiny s x) : Fits s x := e.mono (lle_self _)

omit [Engine.Wide m] in
theorem Fits.mono (e : Fits s y) (h : x ≤ y) : Fits s x := Tiny.mono e (lmono h)

theorem Fits.mul (e : Fits s x) (f : Fits s y) : Fits s (x*y) :=
  (Tiny.add e f).mono (lprod _ _)

theorem Fits.add (e : Fits s x) (f : Fits s y) (h : Large s) : Fits s (x+y) := by
  have a := (le_twoPow x _).mp le_rfl
  have b := (le_twoPow y _).mp le_rfl
  have u := a.trans_le (twoPow_mono (le_self_add : m.R.len x ≤ m.R.len x + m.R.len y))
  have v := b.trans_le (twoPow_mono (le_add_self : m.R.len y ≤ m.R.len x + m.R.len y))
  apply ((Tiny.add e f).add (tiny_one h)).mono
  rw [le_twoPow,twoPow_succ,two_mul]
  exact add_lt_add u v


end
end Rank.Gap

