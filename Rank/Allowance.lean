import Rank.Matrix

/-!
# Standard multiples of the unit proof budget
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {w v a b c d u x y z p q t : T m} {i j k l n e s : m.X} {A B : Fm} {δ : Tok}


structure Job (m : Engine) [Engine.Wide m] where
  p : Plan m
  n : m.X
  tall : ∀ k : ℕ, (k:m.X) < n

namespace Job
variable (D : Job m)

abbrev r := D.p.r
abbrev unit := D.r*D.n

def Modest (s : m.X) := ∃ k : ℕ, s ≤ (k:m.X)*D.unit
def Sparse (x : T m) := ∃ k : ℕ, Band D.r (k:m.X) x
def Cheap (x : T m) := D.Modest (size x) ∧ D.Sparse x
def Fine (x : T m) := Formed x ∧ D.Cheap x
def Name (x : T m) := x.isName ∧ D.Cheap x

theorem scale : D.r ≤ D.unit := by
  have h : (1:m.X) ≤ D.n := by simpa using (D.tall 1).le
  exact (mul_one D.r).ge.trans (mul_le_mul_of_nonneg_left h (nn _))

theorem modest_page : D.Modest D.r := ⟨1,by rw [Nat.cast_one,one_mul]; exact D.scale⟩
theorem single : 1 ≤ D.unit := D.p.one.le.trans D.scale

variable {D}
theorem Modest.weaken (h : D.Modest i) (g : j ≤ i) : D.Modest j :=
  let ⟨k,d⟩ := h; ⟨k,g.trans d⟩
theorem Modest.plus (h : D.Modest i) (g : D.Modest j) : D.Modest (i+j) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := g
  exact ⟨r+s,by rw [Nat.cast_add,add_mul]; exact add_le_add u v⟩

theorem Sparse.join (h : D.Sparse u) (g : D.Sparse v) : D.Sparse (u ⋄ v) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := g
  exact ⟨r+s,by rw [Nat.cast_add]; exact u.join v⟩

theorem Cheap.join (h : D.Cheap u) (g : D.Cheap v) : D.Cheap (u ⋄ v) :=
  ⟨by rw [cat]; exact h.1.plus g.1,h.2.join g.2⟩

variable (D)
theorem cheap_short {k : ℕ} (h : size w ≤ (k:m.X)) : D.Cheap w :=
  ⟨⟨k,h.trans (k_le (pos_iff.mpr D.single) _)⟩,k,.length _ h⟩

theorem cheap_tok (d : Tok) : D.Cheap (tok m d) :=
  D.cheap_short (k := 1) (by rw [st,Nat.cast_one])

theorem name (i : ℕ) : D.Name (letter m i) :=
  ⟨letter_name _ _,D.cheap_short (k := i+1) (by rw [letter_size,Nat.cast_add,Nat.cast_one])⟩

theorem fixed (A : Fm) : D.Fine (std m A) :=
  ⟨Sharp.Grammar.tallies.form_word _,D.cheap_short (sw _ _).le⟩

theorem translated (h : Formed x) (b : size x ≤ D.n) : D.Fine (D.p.U x) := by
  obtain ⟨t,l,g⟩ := D.p.controlled h
  refine ⟨t, ⟨8,l.trans ?_⟩,12*D.p.cap,?_⟩
  · rw [Nat.cast_ofNat,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (nn D.r)) (nn 8)
  · rw [Nat.cast_mul,Nat.cast_ofNat]; exact g

theorem renamed (h : x.isName) (b : size x ≤ D.n) : D.Name (D.p.rename x) :=
  ⟨D.p.renames _,⟨1, by rw [Nat.cast_one,one_mul]; exact (D.p.name_size h).trans (mul_le_mul_of_nonneg_left b (nn D.r))⟩,
    D.p.keep+1,by rw [Nat.cast_add,Nat.cast_one]; exact D.p.near_name _⟩

end Job

end
end Rank.Warp

