import Rank.LedgerPass

/-! Initial word pool and literal factors. The list of slots is standard,
but slot contents and their common width are elements of the ambient model. -/
namespace Rank.Gap.Check

open SIT SIT.Semantics SIT.Words Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section
namespace Preparation
variable {m : Engine} [Engine.Wide m] {s t n i j k z u : m.X}
  {x y r : T m} {ys : List (T m)} {H : m.X → m.X → Prop}

private theorem pooled (u : m.X) (ys : List (T m)) (p : ∀ y ∈ ys, m.R.len y.code ≤ u) :
    ∃ z, m.R.len z ≤ (ys.length : m.X)*u ∧
    ∀ x ∈ ys, ∃ i, i+u ≤ (ys.length : m.X)*u ∧ Slice z i u x.code := by
  induction ys with
  | nil => exact ⟨0,by rw [lzero]; exact nn _,by simp⟩
  | cons y ys ih =>
    obtain ⟨v,a,b⟩ := ih (fun x e => p _ (List.mem_cons_of_mem _ e))
    obtain ⟨z,f,q,l⟩ := glue_end (short _) a (p _ List.mem_cons_self)
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul]
    refine ⟨z,f,?_⟩
    intro x e
    rcases List.mem_cons.mp e with rfl|e
    · exact ⟨_,le_rfl,l⟩
    obtain ⟨i,d,c⟩ := b _ e
    exact ⟨i,d.trans le_self_add,(q.move d).mp c⟩

theorem pool (a : 1 ≤ t) (f : (ys.length : m.X)*t ≤ s)
    (p : ∀ y ∈ ys, size y ≤ t) :
    ∃ z, z ≤ twoPow (8*s) ∧
     ∀ x ∈ ys, ∃ i j, i ≤ 8*s ∧ j ≤ 8*s ∧ field z i j = x.code := by
  have p' : ∀ y ∈ ys, m.R.len y.code ≤ 4*t+1 := by
    intro y e
    rw [word_len]
    counting [p y e]
  obtain ⟨z,b,q⟩ := pooled _ _ p'
  have l := mul_le_mul_of_nonneg_left (show 4*t+1 ≤ 8*t by counting) (nn (ys.length:m.X))
  rw [mul_left_comm _ 8] at l
  have c := l.trans (mul_le_mul_of_nonneg_left f (nn _))
  refine ⟨z,((le_twoPow ..).mp (b.trans c)).le,?_⟩
  intro x e
  obtain ⟨i,d,g⟩ := q _ e
  exact ⟨i,_,le_self_add.trans (d.trans c),le_add_self.trans (d.trans c),
    (field_slice ..).unique g⟩

private theorem parts (x y : T m) :
    (x ⋄ y).code = (y.code : m.X) * (last2 (4*size x)+1) + x.raw := by
  obtain ⟨v,e,a⟩ := word_edge x
  rw [cat_eq,a,(last2_spec ..).mpr e,mul_comm,add_comm]

theorem factor_code (x y r : T m) :
    field (x ⋄ y ⋄ r).code (4*size x) (4*size y) + twoPow (4*size y) = y.code := by
  have t : Slice (x ⋄ y ⋄ r).code (4*size x) (4*size y) y.raw := by
    refine ⟨word_raw y,?_⟩
    intro i e
    exact (Engine.high (last2_is _) (short _) (parts x (y ⋄ r)) (word_raw x)).trans
      (Engine.low (last2_is _) e (parts y r))
  rw [(field_slice ..).unique t,code_eq y,add_comm]

theorem get_factors {L : MarksOn m} (v : m.R.len x.code ≤ u)
    (a : ∀ i j, i ≤ u → j ≤ u → L 0 (field x.code i j + twoPow j)) : Covers L x := by
  rintro y ⟨b,r,rfl⟩
  change m.R.len (b ⋄ y ⋄ r).code ≤ u at v
  rw [word_len,cat,cat] at v
  rw [← factor_code b y r]
  apply a <;> counting [nn (size b),nn (size y),nn (size r)]

end Preparation
end
end Rank.Gap.Check
