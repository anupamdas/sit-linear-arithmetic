import SIT.SharpSize

/-!
# The four-bit digit at any input position

A digit equation has no quantifiers. The equivalent bit comparison is
useful for concatenation, extensionality and extracting substrings.
There are sixteen possible digits. The two unused values are not tokens.
-/
namespace SIT.Sharp
open FragBuss Semantics Words
variable {m : World}
noncomputable section

def offset (m : World) (i : m.D) := m.R.mulFn i (m.R.emb 4)

def Digit (m : World) (x i d : m.D) : Prop :=
  m.R.addFn (m.R.mulFn (m.O.msp (m.O.msp x (offset m i)) (m.R.emb 4)) (m.R.emb 16)) d =
    m.O.msp x (offset m i)

theorem digit_sharp {Γ : FragDef.Ctx m.D} {x i d : FragDef.Fn Γ}
    (hx : FragDef.Num m.O Γ x) (hi : FragDef.Num m.O Γ i) (hd : FragDef.Num m.O Γ d) :
    Pred m.O Γ (fun y => Digit m (x y) (i y) (d y)) := by
  have four := FragDef.Num.emb m.h Γ 4
  have u := hx.msp (FragDef.Num.rmul m.h hi four)
  exact (FragDef.Num.radd m.h
    (FragDef.Num.rmul m.h (u.msp four) (FragDef.Num.emb m.h Γ 16)) hd).eqS u

theorem digit_uniform {Γ : Uniform.Ctx} {x i d : Uniform.Fn Γ}
    (hx : Uniform.Num Γ x) (hi : Uniform.Num Γ i) (hd : Uniform.Num Γ d) :
    Uniform.Pred Γ (fun m y => Digit m (x m y) (i m y) (d m y)) := by
  have four := Uniform.Num.emb Γ 4
  have u := hx.msp (hi.rmul four)
  exact (((u.msp four).rmul (Uniform.Num.emb Γ 16)).radd hd).eq u

variable {x i d a b : m.D}

theorem digit_exists (m : World) (x i : m.D) :
    ∃ d, Digit m x i d ∧ m.R.LT d (m.R.emb 16) :=
  msp_rem m.h (jump16 m.h) _

theorem Digit.unique (ha : Digit m x i a) (hb : Digit m x i b) : a = b :=
  m.R.add_left_cancel (ha.trans hb.symm)

theorem Digit.small (h : Digit m x i d) : m.R.LT d (m.R.emb 16) := by
  obtain ⟨u,e,b⟩ := digit_exists m x i
  exact (h.unique e).symm ▸ b

theorem Digit.bits (h : Digit m x i d) (s : m.D) (hs : m.R.LT s (m.R.emb 4)) :
    Bit m.O x (m.R.addFn (offset m i) s) ↔ Bit m.O d s := by
  rw [m.h.add_eq,← bit_msp m.h]
  change m.R.addFn _ _ = m.O.msp x (offset m i) at h
  rw [← h,m.h.add_eq,m.h.mul_eq]
  exact bit_block m.h (jump16 m.h) _ d hs

theorem digit_bits :
    Digit m x i d ↔ m.R.LT d (m.R.emb 16) ∧
      ∀ s, m.R.LT s (m.R.emb 4) → (Bit m.O x (m.R.addFn (offset m i) s) ↔ Bit m.O d s) := by
  refine ⟨fun h => ⟨h.small,h.bits⟩,?_⟩
  rintro ⟨hd,b⟩
  obtain ⟨a,e,ha⟩ := digit_exists m x i
  have eq := bit_ext m.h (((jump16 m.h).boundary d).mp hd) (((jump16 m.h).boundary a).mp ha)
    fun s hs => (b s hs).symm.trans (e.bits s hs)
  exact eq.symm ▸ e

theorem digit_zero (x : m.D) (h : m.R.LT x (m.R.emb 16)) :
    Digit m x (m.R.emb 0) x := by
  apply digit_bits.mpr
  refine ⟨h,fun s _ => ?_⟩
  rw [offset,m.R.zero_mul,m.R.zero_add]

theorem digit_ticks (m : World) (i : m.D) : Digit m (m.R.emb 0) i (m.R.emb 0) := by
  apply digit_bits.mpr
  refine ⟨(m.R.lt_emb _ _).mpr (by decide),fun s _ => ?_⟩
  rw [m.h.emb_zero]
  exact iff_of_false (bit_zero m.h _) (bit_zero m.h _)

theorem digit_pos {s u : m.D} (hi : m.R.LT i u) (hs : m.R.LT s (m.R.emb 4)) :
    m.R.LT (m.R.addFn (offset m i) s) (offset m u) := by
  apply m.R.lt_of_lt_of_le _ (m.R.mul_le_mul_right (m.R.emb 4) (m.R.discrete hi))
  rw [m.R.add_mul,m.R.one_mul]
  exact (m.R.add_lt_left ..).mpr hs

theorem raw_join (a b : m.R.Word) :
    m.R.addFn (m.R.mulFn b.raw a.scale) a.raw = (a ⋄ b).raw :=
  (m.R.block_division ..).symm

theorem digit_left (a b : m.R.Word) (hi : m.R.LT i (m.h.size a)) :
    Digit m (a ⋄ b).raw i d ↔ Digit m a.raw i d := by
  rw [digit_bits,digit_bits]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [← raw_join,m.h.add_eq _ a.raw,m.h.mul_eq,bit_block m.h (size_jump a) _ _ (digit_pos hi hs)]

theorem digit_right (a b : m.R.Word) :
    Digit m (a ⋄ b).raw (m.R.addFn (m.h.size a) i) d ↔ Digit m b.raw i d := by
  have e : m.O.msp (a ⋄ b).raw (offset m (m.h.size a)) = b.raw :=
    msp_by_rem m.h (size_jump a) (raw_join a b) a.small
  have h : offset m (m.R.addFn (m.h.size a) i) =
      m.O.add (offset m (m.h.size a)) (offset m i) :=
    (m.R.add_mul ..).trans (m.h.add_eq ..)
  unfold Digit
  rw [h,msp_add m.h,e]

end
end SIT.Sharp
