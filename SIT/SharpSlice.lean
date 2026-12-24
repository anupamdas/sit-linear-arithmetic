import SIT.SharpDigit

/-!
# Literal substrings in model words

A slice has a token start and a token length. Equality is tested on a
sharply bounded range of bit offsets. All witnesses for slices come
from cuts of the original unshared word at its actual radix scales.
-/
namespace SIT.Sharp
open FragBuss Semantics Words FragDef
variable {m : World}
noncomputable section
variable {x y u v : m.R.Word} {a b n i d : m.D}

theorem word_ext (len : m.h.size x = m.h.size y)
    (bits : ∀ i, m.R.LT i (offset m (m.h.size x)) → (Bit m.O x.raw i ↔ Bit m.O y.raw i)) :
    x = y := by
  have le := ((size_jump x).boundary _).mp x.small
  have le' := ((size_jump y).boundary _).mp y.small
  rw [← len] at le'
  exact RingOps.Word.ext ((size_eq x y).mp len) (bit_ext m.h le le' bits)

theorem digit_ext (len : m.h.size x = m.h.size y)
    (digits : ∀ i, m.R.LT i (m.h.size x) → ∀ d, Digit m x.raw i d → Digit m y.raw i d) :
    x = y := by
  apply word_ext len
  intro k hk
  have four : m.h.lenOps.Jump (m.R.emb 2) (m.R.emb 4) := Budget.standardJump m.R m.h.lenOps 2
  obtain ⟨s,e,hs⟩ := msp_rem m.h four k
  let j := m.O.msp k (m.R.emb 2)
  have l : m.R.LT j (m.h.size x) := by
    apply (m.R.mul_lt _ _ (m.R.emb 4) (fun h => absurd (m.R.inj h) (by decide))).mp
    exact m.R.lt_of_le_of_lt ((m.R.le_iff ..).mpr ⟨_,e⟩) hk
  obtain ⟨z,h,_⟩ := digit_exists m x.raw j
  rw [← e]
  exact (h.bits s hs).trans ((digits j l _ h).bits s hs).symm

theorem bit_left (a b : m.R.Word) (hi : m.R.LT i (offset m (m.h.size a))) :
    Bit m.O (a ⋄ b).raw i ↔ Bit m.O a.raw i := by
  rw [← raw_join,m.h.add_eq,m.h.mul_eq]
  exact bit_block m.h (size_jump a) _ _ hi

theorem bit_right (a b : m.R.Word) (i : m.D) :
    Bit m.O (a ⋄ b).raw (m.R.addFn (offset m (m.h.size a)) i) ↔ Bit m.O b.raw i := by
  rw [m.h.add_eq,← bit_msp m.h]
  exact (congrArg (fun z => Bit m.O z i) (msp_by_rem m.h (size_jump a) (raw_join a b) a.small)).to_iff

/-- The start is measured from the least significant end of the word. -/
def Slice (x : m.R.Word) (a : m.D) (u : m.R.Word) : Prop :=
  ∃ p q, x = p ⋄ u ⋄ q ∧ m.h.size p = a

theorem slice_exists (le : m.O.le (m.R.addFn a n) (m.h.size x)) :
    ∃ u, Slice x a u ∧ m.h.size u = n := by
  obtain ⟨p,w,e,f⟩ := size_cut x (m.R.trans (m.R.le_add_right ..) le)
  rw [e,size_cat,f] at le
  obtain ⟨u,q,g,eq⟩ := size_cut w ((m.R.add_le_left ..).mp le)
  exact ⟨u,⟨p,q,g ▸ e,f⟩,eq⟩

theorem Slice.bound (h : Slice x a u) : m.O.le (m.R.addFn a (m.h.size u)) (m.h.size x) := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  rw [size_cat,size_cat]
  exact (m.R.add_le_left ..).mpr (m.R.le_add_right ..)

theorem Slice.bits (h : Slice x a u) (hi : m.R.LT i (offset m (m.h.size u))) :
    Bit m.O x.raw (m.R.addFn (offset m a) i) ↔ Bit m.O u.raw i := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  exact (bit_right p _ _).trans (bit_left u q hi)

theorem Slice.digits (h : Slice x a u) (hi : m.R.LT i (m.h.size u)) :
    Digit m x.raw (m.R.addFn a i) d ↔ Digit m u.raw i d := by
  obtain ⟨p,q,rfl,rfl⟩ := h
  exact (digit_right p _).trans (digit_left u q hi)

theorem Slice.unique (h : Slice x a u) (h' : Slice x a v) (len : m.h.size u = m.h.size v) :
    u = v := by
  apply word_ext len
  intro j hj
  exact (h.bits hj).symm.trans (h'.bits (len ▸ hj))

theorem whole_slice (x : m.R.Word) : Slice x (m.R.emb 0) x :=
  ⟨m.stream.empty,m.stream.empty,by
    rw [show x ⋄ m.stream.empty = x from m.stream.rightId _]
    exact (m.stream.leftId _).symm,size_empty m⟩

def Same (x : m.R.Word) (a : m.D) (y : m.R.Word) (b n : m.D) : Prop :=
  m.O.le (m.R.addFn a n) (m.h.size x) ∧ m.O.le (m.R.addFn b n) (m.h.size y) ∧
  ∀ i, m.O.le i (m.O.len x.code) → m.R.LT i (offset m n) →
    (Bit m.O x.raw (m.R.addFn (offset m a) i) ↔ Bit m.O y.raw (m.R.addFn (offset m b) i))

theorem same_iff (h : Slice x a u) (h' : Slice y b v)
    (lu : m.h.size u = n) (lv : m.h.size v = n) : Same x a y b n ↔ u = v := by
  constructor
  · rintro ⟨la,_,eq⟩
    apply word_ext (lu.trans lv.symm)
    intro j hj
    have bound : m.O.le (offset m n) (m.O.len x.code) := by
      change m.M.le _ (m.h.lenOps.len _)
      rw [(size_jump x).code_len x]
      exact m.R.trans (m.R.mul_le_mul_right _ (m.R.trans (m.R.le_add_left ..) la))
        (m.R.le_add_right ..)
    have lt : m.R.LT j (offset m n) := lu ▸ hj
    exact (h.bits hj).symm.trans ((eq j (m.R.trans (m.R.le_of_lt lt) bound) lt).trans
      (h'.bits (lv.symm ▸ lt)))
  · rintro rfl
    exact ⟨lu ▸ h.bound,lu ▸ h'.bound,fun _ _ lt =>
      (h.bits (lu.symm ▸ lt)).trans (h'.bits (lu.symm ▸ lt)).symm⟩

theorem same_slice : Same x a y b n ↔ ∃ u, Slice x a u ∧ Slice y b u ∧ m.h.size u = n := by
  constructor
  · intro h
    obtain ⟨u,s,lu⟩ := slice_exists h.1
    obtain ⟨v,t,lv⟩ := slice_exists h.2.1
    obtain rfl := (same_iff s t lu lv).mp h
    exact ⟨u,s,t,lu⟩
  · rintro ⟨u,s,t,l⟩
    exact (same_iff s t l l).mpr rfl

theorem slice_iff : Slice x a u ↔ Same x a u (m.R.emb 0) (m.h.size u) := by
  rw [same_slice]
  exact ⟨fun h => ⟨u,h,whole_slice _,rfl⟩,
    fun ⟨_,s,t,l⟩ => (t.unique (whole_slice _) l) ▸ s⟩

end
end SIT.Sharp

namespace SIT.Sharp
open FragBuss Semantics Words
variable {m : World}

theorem same_sharp {Γ : FragDef.Ctx m.D} {x y : FragDef.WFn m.h Γ} {a b n : FragDef.Fn Γ}
    (hx : FragDef.WNum m.h Γ x) (ha : FragDef.Num m.O Γ a)
    (hy : FragDef.WNum m.h Γ y) (hb : FragDef.Num m.O Γ b) (hn : FragDef.Num m.O Γ n) :
    Pred m.O Γ (fun u => Same (x u) (a u) (y u) (b u) (n u)) := by
  unfold Same
  apply ((FragDef.Num.radd m.h ha hn).leS hx.size).and
  apply ((FragDef.Num.radd m.h hb hn).leS hy.size).and
  apply hx.code.sharpAll
  intro Δ r e i hi
  have four := FragDef.Num.emb m.h Δ 4
  have bound := FragDef.Num.rmul m.h (hn.lift e) four
  have offA := FragDef.Num.radd m.h (FragDef.Num.rmul m.h (ha.lift e) four) hi
  have offB := FragDef.Num.radd m.h (FragDef.Num.rmul m.h (hb.lift e) four) hi
  exact (bound.leS hi).neg.imp ((Bit.definable (hx.raw.lift e) offA).iff
    (Bit.definable (hy.raw.lift e) offB))

theorem same_uniform {Γ : Uniform.Ctx} {x y : Uniform.WFn Γ} {a b n : Uniform.Fn Γ}
    (hx : Uniform.WNum Γ x) (ha : Uniform.Num Γ a)
    (hy : Uniform.WNum Γ y) (hb : Uniform.Num Γ b) (hn : Uniform.Num Γ n) :
    Uniform.Pred Γ (fun m u => Same (x m u) (a m u) (y m u) (b m u) (n m u)) := by
  unfold Same
  apply ((ha.radd hn).le hx.size).and
  apply ((hb.radd hn).le hy.size).and
  apply hx.code.len.each
  intro Δ r e i hi
  have four := Uniform.Num.emb Δ 4
  have offA := ((ha.lift e).rmul four).radd hi
  have offB := ((hb.lift e).rmul four).radd hi
  exact (hi.lt ((hn.lift e).rmul four)).imp
    (((hx.raw.lift e).bit offA).iff ((hy.raw.lift e).bit offB))

theorem slice_sharp {Γ : FragDef.Ctx m.D} {x u : FragDef.WFn m.h Γ} {a : FragDef.Fn Γ}
    (hx : FragDef.WNum m.h Γ x) (ha : FragDef.Num m.O Γ a) (hu : FragDef.WNum m.h Γ u) :
    Pred m.O Γ (fun s => Slice (x s) (a s) (u s)) :=
  (same_sharp hx ha hu (FragDef.Num.emb m.h Γ 0) hu.size).congr (fun _ => slice_iff.symm)

theorem slice_uniform {Γ : Uniform.Ctx} {x u : Uniform.WFn Γ} {a : Uniform.Fn Γ}
    (hx : Uniform.WNum Γ x) (ha : Uniform.Num Γ a) (hu : Uniform.WNum Γ u) :
    Uniform.Pred Γ (fun m s => Slice (x m s) (a m s) (u m s)) :=
  (same_uniform hx ha hu (Uniform.Num.emb Γ 0) hu.size).congr (fun _ _ => slice_iff.symm)

end SIT.Sharp
