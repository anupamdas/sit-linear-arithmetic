import SIT.SharpReader
import SIT.SharpUniform

/-!
# A single bounded formula for the two-level count reader

These routines only read input numbers. In particular, the packed
storage is a parameter of the formula. They do not assume existence
of a valid table in the object language.
-/
namespace SIT.Sharp.Uniform
open FragBuss LocalCount
variable {Γ Δ : Ctx} {z b r t w x i c a V k l : Fn Γ}

private theorem bit (hw : Num Γ w) (hi : Num Γ i) :
    Pred Γ (fun m y => Bit m.O (w m y) (i m y)) :=
  (hw.msp hi).eq ((hw.msp hi.succ).add (hw.msp hi.succ)).succ

theorem packed (hw : Num Γ w) (ha : Num Γ a) (hk : Num Γ k) (hc : Num Γ c) :
    Pred Γ (fun m y => Packed m.O (w m y) (a m y) (k m y) (c m y)) := by
  unfold Packed
  apply (hc.len.le ha).and
  apply ha.each
  intro Δ s e i hi
  exact ((ha.lift e).le hi).neg.imp
    ((bit (hw.lift e) (((hk.mul ha).lift e).add hi)).iff (bit (hc.lift e) hi))

theorem row (hz : Num Γ z) (ht : Num Γ t) (hw : Num Γ w) (hi : Num Γ i) (hc : Num Γ c) :
    Pred Γ (fun m y => Row m.O (z m y) (t m y) (w m y) (i m y) (c m y)) := by
  have zero := hi.eq (Num.zero Γ)
  unfold Row
  apply (zero.and (hc.eq (Num.zero Γ))).or
  apply zero.neg.and
  apply (hc.le hz.len).and
  apply hz.len.bind
  intro Δ s e k hk
  exact (((hi.lift e).add hk).eq (ht.lift e)).and
    (packed (hw.lift e) (hz.len.len.lift e) hk (hc.lift e))

private theorem field (hz : Num Γ z) (hr : Num Γ r) (hv : Num Γ V) (hk : Num Γ k) (hc : Num Γ c) :
    Pred Γ (fun m y => Field m.O (z m y) (r m y) (V m y) (k m y) (c m y)) := by
  unfold Field
  apply ((hk.eq (Num.zero Γ)).and (hc.eq (Num.zero Γ))).or
  apply hz.len.bind
  intro Δ s e i hi
  apply (hi.succ.eq (hk.lift e)).and
  apply ((hc.lift e).len.le (hr.lift e)).and
  apply (hz.len.lift e).each
  intro Θ t f j hj
  apply (((hr.lift (e.comp f)).le hj).neg).imp
  exact (bit (hc.lift (e.comp f)) hj).iff
    (bit (hv.lift (e.comp f)) (((hi.lift f).mul (hr.lift (e.comp f))).add hj))

private def Test1 (Γ : Ctx) (P : ∀ m, Γ.X m → m.D → Prop) : Prop :=
  ∀ {Δ : Ctx} {s : Proj Δ Γ}, Ext Δ Γ s → ∀ {i : Fn Δ},
    Num Δ i → Pred Δ (fun m y => P m (s m y) (i m y))

private def Test2 (Γ : Ctx) (C : ∀ m, Γ.X m → m.D → m.D → Prop) : Prop :=
  ∀ {Δ : Ctx} {s : Proj Δ Γ}, Ext Δ Γ s → ∀ {i j : Fn Δ},
    Num Δ i → Num Δ j → Pred Δ (fun m y => C m (s m y) (i m y) (j m y))

variable {P : ∀ m, Γ.X m → m.D → Prop} {C : ∀ m, Γ.X m → m.D → m.D → Prop}

private theorem Test2.lift (hp : Test2 Γ C) {s : Proj Δ Γ} (e : Ext Δ Γ s) :
    Test2 Δ (fun m y => C m (s m y)) :=
  fun {_ _} e' {_ _} => hp (e.comp e')

private theorem runs (hz : Num Γ z) (hr : Num Γ r) (hl : Num Γ l)
    (hC : Test2 Γ C) (ha : Num Γ a) (hv : Num Γ V) (hk : Num Γ k) :
    Pred Γ (fun m y => Runs m.O (z m y) (r m y) (l m y) (C m y) (a m y) (V m y) (k m y)) := by
  unfold Runs
  apply hz.len.each
  intro Δ s e i hi
  apply (((hk.lift e).le hi).neg).imp
  apply (hz.len.lift e).bind
  intro Θ t f u hu
  have ef := e.comp f
  apply (field (hz.lift ef) (hr.lift ef) (hv.lift ef) (hi.lift f) hu).and
  apply (hz.len.lift ef).bind
  intro Λ p g d hd
  have efg := ef.comp g
  have hi' := hi.lift (f.comp g)
  apply (hC efg ((ha.lift efg).add (hi'.mul (hl.lift efg))) hd).and
  exact field (hz.lift efg) (hr.lift efg) (hv.lift efg) hi'.succ ((hu.lift g).add hd)

private theorem stage (hz : Num Γ z) (hr : Num Γ r) (hl : Num Γ l)
    (hC : Test2 Γ C) (ha : Num Γ a) (hk : Num Γ k) (hc : Num Γ c) :
    Pred Γ (fun m y => Stage m.O (z m y) (r m y) (l m y) (C m y) (a m y) (k m y) (c m y)) := by
  unfold Stage
  apply (hc.le (hk.mul hl)).and
  apply hz.len.bind
  intro Δ s e V hv
  exact (runs (hz.lift e) (hr.lift e) (hl.lift e) (hC.lift e)
    (ha.lift e) hv (hk.lift e)).and
    (field (hz.lift e) (hr.lift e) hv (hk.lift e) (hc.lift e))

private theorem widthTerm (hr : Num Γ r) (n : Nat) :
    Num Γ (fun m y => width m.O (r m y) n) := by
  induction n with
  | zero => exact Num.one Γ
  | succ n ih => exact hr.mul ih

private theorem tree (hz : Num Γ z) (hr : Num Γ r) (hp : Test1 Γ P) (n : Nat) :
    Test2 Γ (fun m y => Tree m.O (z m y) (r m y) (P m y) n) := by
  induction n with
  | zero =>
    intro Δ s e a c ha hc
    exact ((hp e ha).and (hc.eq (Num.one Δ))).or
      ((hp e ha).neg.and (hc.eq (Num.zero Δ)))
  | succ n ih =>
    intro Δ s e a c ha hc
    exact stage (hz.lift e) (hr.lift e) ((widthTerm hr n).lift e)
      (ih.lift e) ha (hr.lift e) hc

private theorem count (hz : Num Γ z) (hb : Num Γ b) (hr : Num Γ r)
    (hp : Test1 Γ P) (ha : Num Γ a) (hc : Num Γ c) :
    Pred Γ (fun m y => Count m.O (z m y) (b m y) (r m y) (P m y) (a m y) (c m y)) := by
  have h := hb.eq (Num.one Γ)
  have e : Ext Γ Γ (fun _ y => y) := ⟨Nat.le_refl _,fun h => h⟩
  exact (hc.le hb).and ((h.and (tree hz hr hp 0 e ha hc)).or
    (h.neg.and (tree hz hr hp 4 e ha hc)))

theorem reader {F : ∀ m : World, m.D → m.D → Prop}
    (hz : Num Γ z) (hb : Num Γ b) (hr : Num Γ r) (ht : Num Γ t) (hw : Num Γ w)
    (hx : Num Γ x) (hi : Num Γ i) (hc : Num Γ c)
    (hf : ∀ {Δ : Ctx} {a j : Fn Δ}, Num Δ a → Num Δ j → Pred Δ (fun m y => F m (a m y) (j m y))) :
    Pred Γ (fun m y => Blocks.Reader m.O (z m y) (b m y) (r m y)
      (t m y) (w m y) (F m (x m y)) (i m y) (c m y)) := by
  unfold Blocks.Reader Blocks.Read
  apply hz.len.bind
  intro Δ r' e j hj
  have mul := hj.mul (hb.lift e)
  apply (mul.le (hi.lift e)).and
  apply ((hj.succ.mul (hb.lift e)).le (hi.lift e)).neg.and
  apply (hz.len.lift e).bind
  intro Θ s f u hu
  have ef := e.comp f
  apply (row (hz.lift ef) (ht.lift ef) (hw.lift ef) (hj.lift f) hu).and
  apply (hz.len.lift ef).bind
  intro Ξ p g d hd
  have efg := ef.comp g
  refine Pred.and ?_ (((hu.lift g).add hd).eq (hc.lift efg))
  apply count (P := fun m y j => F m (x m (r' m (s m (p m y)))) j ∧ ¬m.O.le (i m (r' m (s m (p m y)))) j)
    (hz.lift efg) (hb.lift efg) (hr.lift efg) _ (mul.lift (f.comp g)) hd
  intro Ω v h j' hj'
  exact (hf (hx.lift (efg.comp h)) hj').and ((hi.lift (efg.comp h)).le hj').neg

end SIT.Sharp.Uniform
