import Rank.Signed

/-!
# Order on the difference ring
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} 


def incl (a : m.X) : m.Z := Z.pair a 0

theorem incl_zero : incl (0 : m.X) = 0 := rfl
theorem incl_one : incl (1 : m.X) = 1 := rfl

theorem incl_add (a b : m.X) : incl (a+b) = incl a + incl b := by
  simp only [incl,Z.add,add_zero]

theorem incl_mul (a b : m.X) : incl (a*b) = incl a * incl b := by
  simp only [incl,Z.mul,mul_zero,zero_mul,add_zero]

theorem incl_eq {a b : m.X} : incl a = incl b ↔ a=b := by
  simp [incl,Z.eq]

theorem incl_cast (n : ℕ) : incl (n:m.X) = (n:m.Z) := by
  induction n with
  | zero => simp only [Nat.cast_zero,incl_zero]
  | succ n ih => simp only [Nat.cast_succ,incl_add,ih,incl_one]

theorem incl_ofNat (n : ℕ) [n.AtLeastTwo] :
    incl (OfNat.ofNat n:m.X) = (OfNat.ofNat n:m.Z) := by
  simpa only [Nat.cast_ofNat] using (incl_cast (m := m) n)

theorem incl_pow (a : m.X) (n : ℕ) : incl (a^n) = (incl a)^n := by
  induction n with
  | zero => simp only [pow_zero,incl_one]
  | succ n ih => simp only [pow_succ,incl_mul,ih]

namespace Z
private def below (a b : m.Z) : Prop := ∃ c, a+incl c=b

theorem below_pair {a b c d : m.X} : below (pair a b) (pair c d) ↔ a+d ≤ c+b := by
  simp only [below,incl,add,eq,add_zero]
  exact ⟨fun ⟨v,h⟩ => (diff' v h), fun e => (diff'' e)⟩
where
  diff' (v : m.X) (h : a+v+d=c+b) : a+d ≤ c+b := by rw [←h,add_right_comm]; exact le_self_add
  diff'' (e : a+d ≤ c+b) : ∃ v, a+v+d=c+b := by
    obtain ⟨v,h⟩ := diff e
    exact ⟨v,by rwa [add_right_comm]⟩

instance : LinearOrder m.Z where
  le := below
  le_refl x := ⟨0,by rw [incl_zero,add_zero]⟩
  le_trans := by
    rintro a b c ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,by rw [incl_add,add_assoc]⟩
  le_antisymm := by
    intro a b
    induction a using ind; induction b using ind
    rw [below_pair,below_pair,eq]; exact fun h d => h.antisymm d
  le_total := by
    intro a b
    induction a using ind; induction b using ind
    rw [below_pair,below_pair]; exact le_total _ _
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem le_iff {a b : m.Z} : a ≤ b ↔ ∃ c, a + incl c = b := Iff.rfl
theorem pos {a : m.Z} : 0 < a ↔ ∃ c : m.X, 0 < c ∧ a = incl c := by
  constructor
  · intro p
    obtain ⟨c,h⟩ := le_iff.mp p.le
    rw [zero_add] at h
    refine ⟨c, (nn c).lt_of_ne ?_, h.symm⟩
    rintro e
    rw [← e,incl_zero] at h
    exact p.ne h
  rintro ⟨c,h,rfl⟩
  exact (le_iff.mpr ⟨c,zero_add _⟩).lt_of_ne (by rw [ne_eq,←incl_zero,incl_eq]; exact h.ne)

instance : IsOrderedAddMonoid m.Z where
  add_le_add_left := by
    intro a b h c
    obtain ⟨d,rfl⟩ := le_iff.mp h
    exact le_iff.mpr ⟨d,add_assoc ..⟩

instance : ZeroLEOneClass m.Z := ⟨le_iff.mpr ⟨1,zero_add _⟩⟩
instance : Nontrivial m.Z := ⟨0,1,by rw [ne_eq,← incl_zero,← incl_one,incl_eq]; exact zero_ne_one⟩

instance : IsStrictOrderedRing m.Z := by
  apply IsStrictOrderedRing.of_mul_pos
  intro a b p q
  obtain ⟨c,h,rfl⟩ := pos.mp p
  obtain ⟨d,g,rfl⟩ := pos.mp q
  exact pos.mpr ⟨c*d,mul_pos h g,(incl_mul ..).symm⟩

end Z

theorem incl_le {a b : m.X} : incl a ≤ incl b ↔ a ≤ b := by
  change Z.below (Z.pair a 0) (Z.pair b 0) ↔ _
  rw [Z.below_pair,add_zero,add_zero]

theorem incl_lt {a b : m.X} : incl a < incl b ↔ a < b := by
  rw [←not_le,incl_le,not_le]

theorem incl_nn (a : m.X) : 0 ≤ incl a := by rw [←incl_zero,incl_le]; exact nn a


end
end Rank.Engine

