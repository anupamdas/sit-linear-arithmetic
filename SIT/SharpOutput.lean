import SIT.SharpToken

/-! # Converting a block of raw output bits to the corresponding ordinary word -/
namespace SIT.Sharp
variable {m : World} {x n z : m.D}

theorem word_exists (hn : m.O.le (offset m n) (m.O.len z))
    (hx : m.O.le (m.O.len x) (offset m n)) :
    ∃ w : m.R.Word, m.h.size w = n ∧ w.raw = x := by
  obtain ⟨p,_,hp,_⟩ := m.h.bit_power hn
  let w : m.R.Word := ⟨p,x,jump_radix m.h hp,(hp.boundary _).mpr hx⟩
  exact ⟨w,m.h.size_of_jump hp,rfl⟩

theorem word_prefix (hn : m.O.le (offset m n) (m.O.len z)) (x : m.D) :
    ∃ w : m.R.Word, m.h.size w = n ∧ ∀ i, m.R.LT i n →
      ∀ d, Digit m w.raw i d ↔ Digit m x i d := by
  obtain ⟨p,_,hp,_⟩ := m.h.bit_power hn
  obtain ⟨r,e,hr⟩ := msp_rem m.h hp x
  let w : m.R.Word := ⟨p,r,jump_radix m.h hp,hr⟩
  refine ⟨w,m.h.size_of_jump hp,fun i hi d => ?_⟩
  rw [digit_bits,digit_bits]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  have bit := bit_block m.h hp (m.O.msp x (offset m n)) r (digit_pos hi hs)
  rw [← m.h.mul_eq,← m.h.add_eq,e] at bit
  rw [bit]

end SIT.Sharp
