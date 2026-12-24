import SIT.SharpOutput
import SIT.SharpCount

/-! # Low-first printing of a sharp digit prescription as an ordinary word -/
namespace SIT.Sharp
open FragBuss FragModal FragDef Semantics
variable {m : World} {Γ : Ctx m.D} {σ : Val m.D} {x : Γ.X}
    {z n b : Fn Γ} {F : Γ.X → m.D → m.D → Prop}

private def Ink (m : World) (z n b : m.D) (F : m.D → m.D → Prop) (q : m.D) :=
  ∃ i, m.O.le i (m.O.len z) ∧ m.R.LT i n ∧
    ∃ l, m.O.le l (m.O.len b) ∧ m.R.LT l (m.R.emb 4) ∧ m.R.addFn (offset m i) l = q ∧
      ∃ d, m.O.le d (m.O.len b) ∧ m.R.LT d (m.R.emb 16) ∧ F i d ∧ Bit m.O d l

private theorem Ink.definable (hz : Num m.O Γ z) (hn : Num m.O Γ n) (hb : Num m.O Γ b)
    (hf : RuleDef m.O Γ F) :
    TestDef m.O Γ (fun y => Ink m (z y) (n y) (b y) (F y)) := by
  intro Δ s g q hq
  unfold Ink
  apply (hz.lift g).sharpEx
  intro Θ r e i hi
  let u := g.comp e
  apply ((hn.lift u).leS hi).neg.and
  apply (hb.lift u).sharpEx
  intro Ψ p k l hl
  have four := Num.emb m.h Ψ 4
  apply (four.leS hl).neg.and
  apply ((Num.radd m.h (Num.rmul m.h (hi.lift k) four) hl).eqS (hq.lift (e.comp k))).and
  apply (hb.lift (u.comp k)).sharpEx
  intro Ω _ a d hd
  exact ((Num.emb m.h Ω 16).leS hd).neg.and
    ((hf ((u.comp k).comp a) (hi.lift (k.comp a)) hd).and (Bit.definable hd (hl.lift a)))

theorem offset_capacity {n z : m.D} (small : m.O.le n (m.O.len z)) :
    m.O.le (offset m n) (m.O.len (power m.R (m.R.addFn z (m.R.emb 2)) (2*4))) := by
  let h := m.h.discrete
  apply h.trans _ (capacity m.h z 4)
  unfold offset
  rw [m.h.mul_eq,h.mul_comm]
  exact h.trans (mul_l m.h _ small) (le_add m.h _ _)

theorem printDigits (hx : Γ.sat σ x) (hz : Num m.O Γ z) (hn : Num m.O Γ n)
    (hf : RuleDef m.O Γ F) (small : m.O.le (n x) (m.O.len (z x)))
    (unique : ∀ i d e, m.R.LT i (n x) → m.R.LT d (m.R.emb 16) → F x i d →
      m.R.LT e (m.R.emb 16) → F x i e → e = d) :
    ∃ w : m.R.Word, m.h.size w = n x ∧
      ∀ i d, m.R.LT i (n x) → m.R.LT d (m.R.emb 16) → F x i d → Digit m w.raw i d := by
  let h := m.h.discrete
  let B := power m.R (m.R.addFn m.O.one (m.R.emb 2)) (2*16)
  have ub : m.O.le (m.R.emb 16) (m.O.len B) := by
    have k := capacity m.h m.O.one 16
    rw [m.h.len_one,h.mul_one] at k
    exact h.trans (le_add m.h _ _) k
  have cap := offset_capacity (m := m) small
  let P : Γ.push.X → m.D → Prop := fun y => Ink m (z y.1) (n y.1) y.2 (F y.1)
  obtain ⟨raw,fit,eq⟩ := bitComp m.h (G := P) (Ctx.assign hx B)
    (Ink.definable (m := m) (F := fun y : Γ.push.X => F y.1)
      (hz.lift Γ.ext) (hn.lift Γ.ext) (Num.last m.O Γ) (hf.lift Γ.ext)) cap
  obtain ⟨w,sz,rfl⟩ := word_exists (m := m) cap fit
  refine ⟨w,sz,?_⟩
  intro i d hi hd tr
  apply digit_bits.mpr
  refine ⟨hd,?_⟩
  intro l hl
  rw [eq _ (digit_pos hi hl)]
  constructor
  · rintro ⟨i',_,_,l',_,hl',g,d',_,hd',tr',bit⟩
    unfold offset at g
    rw [m.h.add_eq,m.h.add_eq,m.h.mul_eq,m.h.mul_eq] at g
    obtain ⟨rfl,rfl⟩ := Packed.address m.h hl' hl g
    rw [unique _ _ _ hi hd tr hd' tr'] at bit
    exact bit
  · intro bit
    exact ⟨i,h.trans (m.R.le_of_lt hi) small,hi,l,h.trans (m.R.le_of_lt hl)
      (h.trans ((m.R.le ..).mpr (by decide : 4 ≤ 16)) ub),hl,rfl,
      d,h.trans (m.R.le_of_lt hd) ub,hd,tr,bit⟩

end SIT.Sharp
