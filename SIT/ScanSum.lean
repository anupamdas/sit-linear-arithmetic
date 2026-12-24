import SIT.ScanCount

/-! The local carry identity and its implication for adjoining one symbol. -/
namespace SIT.Scan
open Param (Model)
open UniformB
variable {m : Model} {a b d x y z t : m.R.Word} {H : Test}

theorem flag_scale (m : Model) (P : Prop) :
    (flag m P).scale = m.R.emb (16 ^ bit P) := by
  by_cases h : P <;> simp only [flag, bit,h,if_true,if_false] <;> rfl

private theorem bit_eq (p : Prop) {u : Nat} (h : p ↔ u = 1)
    (hu : u = 0 ∨ u = 1) : bit p = u := by
  rcases hu with rfl|rfl <;> simp [bit,h]

theorem output_balance (m : Model) {i : Nat} (hi : i ≤ 3) :
    2 * bit (high m (output m i)) + bit (oddDigit (output m i)) = i := by
  have e : (output m i).raw = m.R.emb i := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  have ih : high m (output m i) ↔ 2 ≤ i := by rw [high,e,m.R.le]
  have io : oddDigit (output m i) ↔ i = 1 ∨ i = 3 := by
    rw [oddDigit,e,m.R.add_emb]
    exact or_congr ⟨m.R.inj,congrArg _⟩ ⟨fun h => (m.R.inj h).symm,fun h => congrArg _ h.symm⟩
  simp only [bit,ih,io]
  split <;> split <;> omega

theorem emit_balance (H : Test) (y a b : m.R.Word) :
    2 * bit (high m (emit H y a b)) + bit (carry (y ⋄ emit H y a b)) =
      bit (carry y) + bit (H m a) + bit (H m b) := by
  unfold emit
  rw [carry_snoc y (one_output _)]
  apply output_balance
  have := bit_cases (carry y)
  have := bit_cases (H m a)
  have := bit_cases (H m b)
  omega

theorem combine_scale (H : Test) (y a t : m.R.Word) :
    (combine H y a t).scale = m.R.mulFn (sq t)
      (m.R.emb (16 ^ (bit (carry y) + bit (extra H a)))) := by
  simp only [combine,scaleJoin,flag_scale,m.R.mul_assoc,m.R.mul_emb,Nat.pow_add,sq]

theorem combine_empty (H : Test) (y t : m.R.Word) :
    (combine H y (m.R.stream m.ind).empty t).scale =
      m.R.mulFn (sq t) (m.R.emb (16 ^ bit (carry y))) := by
  rw [combine_scale]
  simp [extra,not_one_empty,bit]

theorem combine_one (H : Test) (y t : m.R.Word) (ha : One a) :
    (combine H y a t).scale =
      m.R.mulFn (sq t) (m.R.emb (16 ^ (bit (carry y) + bit (H m a)))) := by
  rw [combine_scale]
  simp [extra,ha]

theorem square_mul {u v w : m.D} (h : u = m.R.mulFn v w) :
    m.R.mulFn u u = m.R.mulFn (m.R.mulFn v v) (m.R.mulFn w w) := by
  rw [h,← m.R.mul_assoc,m.R.mul_assoc v w v,m.R.mul_comm w v,← m.R.mul_assoc,
    m.R.mul_assoc (m.R.mulFn v v)]

def Increment (H : Test) (hH : TestDef H) (x a : m.R.Word) :=
  (tally H hH (x ⋄ a)).scale =
    m.R.mulFn (tally H hH x).scale (m.R.emb (16 ^ bit (H m a)))

theorem even_inc (hH : TestDef H) (h : Even H x y) (hb : One b) : Increment H hH x b := by
  have h0 : Half H x y (m.R.stream m.ind).empty := .inl ⟨rfl,h⟩
  have h1 : Half H (x ⋄ b) y b := .inr ⟨hb,_,rfl,h⟩
  rw [Increment,h0.tally hH,h1.tally hH,combine_empty,combine_one _ _ _ hb,
    m.R.mul_assoc,m.R.mul_emb,Nat.pow_add]

theorem odd_inc (hH : TestDef H) (h : Even H z y) (ha : One a) (hb : One b)
    (ih : Increment high highDef y (emit H y a b)) : Increment H hH (z ⋄ a) b := by
  have h0 : Half H (z ⋄ a) y a := .inr ⟨ha,_,rfl,h⟩
  have h1 : Half H ((z ⋄ a) ⋄ b) (y ⋄ emit H y a b) (m.R.stream m.ind).empty :=
    .inl ⟨rfl,(even_snoc ha hb (one_output _)).mpr ⟨h,rfl⟩⟩
  rw [Increment,h0.tally hH,h1.tally hH,combine_empty,combine_one _ _ _ ha]
  unfold Increment at ih
  rw [sq,square_mul ih, m.R.mul_assoc,m.R.mul_emb,m.R.mul_emb,m.R.mul_assoc (sq _),m.R.mul_emb]
  simp only [sq,← Nat.pow_add,← Nat.two_mul,emit_balance]

theorem tally_one (H : Test) (hH : TestDef H) {d : m.R.Word} (hd : One d)
    (_hc : (m.R.stream m.ind).clean d) : (tally H hH d).scale = m.R.emb (16 ^ bit (H m d)) := by
  have h := even_inc hH (even_nil H m) hd
  rw [Increment,leftId,tally_nil] at h
  exact h.trans (m.R.one_mul _)

end SIT.Scan
