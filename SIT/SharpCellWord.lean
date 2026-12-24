import SIT.SharpCellRead
import SIT.FragModalReplayDef

/-! # Sharp access to completed padded word entries -/
namespace SIT.Sharp.CellWord
open FragDef Semantics FragModal
variable {m : World} {Γ : Ctx m.D}

private def DataBit (m : World) (Z u N w p n j : m.D) :=
  ∃ i, m.O.le i (m.O.len Z) ∧ m.R.LT i n ∧
    ∃ s, m.O.le s (m.O.len (m.R.emb 16)) ∧ m.R.LT s (m.R.emb 4) ∧
      m.R.addFn (offset m i) s = j ∧
      ∃ d, m.O.le d (m.O.len Z) ∧ Cell m.O Z u N w (m.O.add p i) d ∧ Bit m.O d s

private theorem read_bit {Z u N w p width j : m.D} {v : m.R.Word}
    (h : CellWord m Z u N w p width v) :
    DataBit m Z u N w p (m.h.size v) j ↔ Bit m.O v.raw j := by
  constructor
  · rintro ⟨i,_,lt,s,_,hs,rfl,d,_,cell,bit⟩
    exact (((h.letter lt).mp cell).bits s hs).mpr bit
  · intro bit
    have four : m.h.lenOps.Jump (m.R.emb 2) (m.R.emb 4) :=
      Budget.standardJump m.R m.h.lenOps 2
    obtain ⟨s,e,hs⟩ := msp_rem m.h four j
    let i := m.O.msp j (m.R.emb 2)
    have lo : m.R.LT i (m.h.size v) := by
      apply (m.R.mul_lt _ _ (m.R.emb 4) (fun h => absurd (m.R.inj h) (by decide))).mp
      exact m.R.lt_of_le_of_lt ((m.R.le_iff ..).mpr ⟨_,e⟩) (WordDef.raw_lt bit)
    have sl : m.O.le s (m.O.len (m.R.emb 16)) := by
      change m.M.le _ (m.h.lenOps.len _)
      rw [(jump16 m.h).2]
      exact m.R.trans (m.R.le_of_lt hs) (m.R.le_add_right ..)
    obtain ⟨d,dig,_⟩ := digit_exists m v.raw i
    have cell := h.letters _ _ lo dig
    refine ⟨i,m.R.trans (m.R.le_of_lt lo) (m.R.trans h.fits h.small),lo,s,sl,hs,e,
      _,cell.1,cell,(dig.bits _ hs).mp ?_⟩
    exact e.symm ▸ bit

variable {Z u N w p width n j : Fn Γ} {v : WFn m.h Γ}
    (hZ : Num m.O Γ Z) (hu : Num m.O Γ u) (hN : Num m.O Γ N)
    (hw : Num m.O Γ w) (hp : Num m.O Γ p) (hwidth : Num m.O Γ width)
include hZ hu hN hw hp

private theorem DataBit.defn (hn : Num m.O Γ n) (hj : Num m.O Γ j) :
    Pred m.O Γ (fun x => DataBit m (Z x) (u x) (N x) (w x) (p x) (n x) (j x)) := by
  unfold DataBit
  apply hZ.sharpEx
  intro Δ r e i hi
  apply ((hn.lift e).leS hi).neg.and
  apply (Num.emb m.h Δ 16).sharpEx
  intro Θ t f s hs
  have four := Num.emb m.h Θ 4
  let g := e.comp f
  apply (four.leS hs).neg.and
  apply ((Num.radd m.h (Num.rmul m.h (hi.lift f) four) hs).eqS (hj.lift g)).and
  apply (hZ.lift g).sharpEx
  intro Ξ q l d hd
  let a := g.comp l
  exact (Cell.definable (hZ.lift a) (hu.lift a) (hN.lift a) (hw.lift a)
    ((hp.lift a).add (hi.lift (f.comp l))) hd).and (Bit.definable hd (hs.lift l))

theorem wordDef (hn : Num m.O Γ (fun x => m.h.size (v x)))
    (h : ∀ x, CellWord m (Z x) (u x) (N x) (w x) (p x) (width x) (v x)) :
    WordDef m Γ v := by
  refine ⟨hn,?_,?_⟩
  · have hb := Num.power m.h (Num.radd m.h hZ (Num.emb m.h Γ 2)) (2*4)
    refine ⟨_,(hb.add hb).succ,?_⟩
    intro x
    let b := power m.R (m.R.addFn (Z x) (m.R.emb 2)) (2*4)
    have fit : m.R.LT (offset m (m.h.size (v x))) (m.O.len b) := by
      apply succ_not_le m.h
      apply m.R.trans _ (capacity m.h (Z x) 4)
      apply add_r m.h
      unfold offset
      rw [m.h.mul_eq,m.h.discrete.mul_comm]
      exact mul_l m.h _ (m.R.trans (h x).fits (h x).small)
    have len : m.O.le (m.O.len (v x).code) (m.O.len b) := by
      change m.M.le (m.h.lenOps.len _) _
      rw [(size_jump _).code_len,m.h.add_eq,m.h.emb_one]
      exact m.h.discrete.discrete fit
    apply (m.h.discrete.total ..).resolve_right
    intro bad
    have large : m.O.le (m.O.len (m.O.succ (m.O.add b b))) (m.O.len (v x).code) :=
      m.h.len_mono bad
    rw [m.h.len_odd] at large
    exact m.h.discrete.succ_gt _ (m.R.trans large len)
  · intro Δ r e k hk
    exact (DataBit.defn (hZ.lift e) (hu.lift e) (hN.lift e) (hw.lift e)
      (hp.lift e) (hn.lift e) hk).congr fun y => read_bit (h (r y))

include hwidth

theorem Shape.defn (hn : Num m.O Γ n) :
    Pred m.O Γ (fun x => Shape m (Z x) (u x) (N x) (w x) (p x) (width x) (n x)) := by
  unfold Shape
  apply (hwidth.leS hZ.len).and
  apply (hn.leS hwidth).and
  apply hZ.sharpAll
  intro Δ r e i hi
  apply ((hwidth.lift e).leS hi).neg.imp
  apply (hZ.lift e).sharpEx
  intro Θ t f d hd
  let g := e.comp f
  exact (Cell.definable (hZ.lift g) (hu.lift g) (hN.lift g) (hw.lift g)
    ((hp.lift g).add (hi.lift f)) hd).and
    (((hn.lift g).leS (hi.lift f)).neg.iff ((Num.emb m.h Θ 16).leS hd).neg)

/-- Quantification over a completed padded entry is implemented by a
sharp quantifier for its length and sharply readable bits. The existence
of the model word follows separately by bit comprehension. -/
theorem bind {F : Γ.X → m.R.Word → Prop}
    (hF : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {v : WFn m.h Δ},
      WordDef m Δ v → Pred m.O Δ (fun y => F (r y) (v y))) :
    Pred m.O Γ (fun x => ∃ v, CellWord m (Z x) (u x) (N x) (w x) (p x) (width x) v ∧ F x v) := by
  let P := fun x n => Shape m (Z x) (u x) (N x) (w x) (p x) (width x) n
  let Q := fun x n => ∃ v, CellWord m (Z x) (u x) (N x) (w x) (p x) (width x) v ∧
    m.h.size v = n ∧ F x v
  refine (hZ.sharpEx (F := fun x n => P x n ∧ Q x n) ?_).congr ?_
  · intro Δ r e n hn
    let U := fun y => P (r y) (n y)
    let Θ := Δ.sub U
    let f := Δ.subExt U
    let g := e.comp f
    apply (Shape.defn (hZ.lift e) (hu.lift e) (hN.lift e) (hw.lift e)
      (hp.lift e) (hwidth.lift e) hn).guard
    have witness (y : Θ.X) := Shape.exists_word (show P _ _ from y.property)
    let v : WFn m.h Θ := fun y => (witness y).choose
    have spec (y : Θ.X) := (witness y).choose_spec
    have hv : WordDef m Θ v :=
      wordDef (width := fun y : Θ.X => width (r y.val)) (hZ.lift g) (hu.lift g) (hN.lift g) (hw.lift g)
        (hp.lift g) ((hn.lift f).congr (fun y => (spec y).2.symm)) (fun y => (spec y).1)
    refine (hF g hv).congr ?_
    intro y
    constructor
    · exact fun h => ⟨_,(spec y).1,(spec y).2,h⟩
    · rintro ⟨v',hv',_,ok⟩
      exact (show v' = v y from hv'.unique (spec y).1) ▸ ok
  · intro x
    constructor
    · rintro ⟨_,_,_,v,h,_,ok⟩
      exact ⟨_,h,ok⟩
    · rintro ⟨v,h,ok⟩
      exact ⟨_,m.R.trans h.fits h.small,h.shape,v,h,rfl,ok⟩

theorem defn (hv : WordDef m Γ v) :
    Pred m.O Γ (fun x => CellWord m (Z x) (u x) (N x) (w x) (p x) (width x) (v x)) := by
  refine (bind hZ hu hN hw hp hwidth (F := fun x u => u = v x)
    (fun {_ _} e {_} h => h.eq (hv.lift e))).congr ?_
  intro x
  exact ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨_,h,rfl⟩⟩

end SIT.Sharp.CellWord
