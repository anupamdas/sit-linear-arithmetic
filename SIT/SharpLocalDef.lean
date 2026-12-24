import SIT.SharpBits
import SIT.SharpBudget

/-!
Local counting in four levels of sharply bounded quantifiers. At each level
a single number at most |z| contains all r partial sums, each in r bits.
The empty initial sum occupies no bits.
-/
namespace SIT.Sharp.LocalCount
open Semantics FragBuss FragDef
variable {D : Type} {R : Ops D} {Γ Δ : Ctx D} {s : Δ.X → Γ.X}

def Test (R : Ops D) (Γ : Ctx D) (P : Γ.X → D → Prop) : Prop :=
  ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {i : Fn Δ},
    Num R Δ i → Pred R Δ (fun x => P (s x) (i x))

theorem Test.lift {P : Γ.X → D → Prop} (hp : Test R Γ P) (e : Ext Δ Γ s) :
    Test R Δ (fun x => P (s x)) :=
  fun {_ _} e' {_} => hp (e.comp e')

def Field (R : Ops D) (z r V k c : D) : Prop :=
  (k = R.zero ∧ c = R.zero) ∨ ∃ i, R.le i (R.len z) ∧ R.succ i=k ∧
    R.le (R.len c) r ∧ ∀ j, R.le j (R.len z) → ¬R.le r j →
      (Bit R c j ↔ Bit R V (R.add (R.mul i r) j))

def width (R : Ops D) (r : D) : Nat → D
  | 0 => R.one
  | n+1 => R.mul r (width R r n)

def Runs (R : Ops D) (z r l : D) (C : D → D → Prop) (a V k : D) : Prop :=
  ∀ i, R.le i (R.len z) → ¬R.le k i →
    ∃ u, R.le u (R.len z) ∧ Field R z r V i u ∧
    ∃ d, R.le d (R.len z) ∧ C (R.add a (R.mul i l)) d ∧
    Field R z r V (R.succ i) (R.add u d)

def Stage (R : Ops D) (z r l : D) (C : D → D → Prop) (a k c : D) : Prop :=
  R.le c (R.mul k l) ∧ ∃ V, R.le V (R.len z) ∧ Runs R z r l C a V k ∧ Field R z r V k c

def Tree (R : Ops D) (z r : D) (P : D → Prop) : Nat → D → D → Prop
  | 0, a, c => (P a ∧ c=R.one) ∨ (¬P a ∧ c=R.zero)
  | n+1, a, c => Stage R z r (width R r n) (Tree R z r P n) a r c

def Count (R : Ops D) (z b r : D) (P : D → Prop) (a c : D) : Prop :=
  R.le c b ∧ ((b=R.one ∧ Tree R z r P 0 a c) ∨ (b≠R.one ∧ Tree R z r P 4 a c))

theorem Count.le {z b r a c : D} {P : D → Prop} (h : Count R z b r P a c) :
    R.le c b := h.1

theorem Field.defn : Def5 R (Field R) := by
  intro Γ z r V k c hz hr hv hk hc
  apply ((hk.eqS (Num.zero R Γ)).and (hc.eqS (Num.zero R Γ))).or
  apply hz.sharpEx
  intro Δ s e i hi
  apply (hi.succ.eqS (hk.lift e)).and
  apply (((hc.lift e).len).leS (hr.lift e)).and
  apply (hz.lift e).sharpAll
  intro Θ t f j hj
  apply (((hr.lift (e.comp f)).leS hj).neg).imp
  exact (Bit.definable (hc.lift (e.comp f)) hj).iff
    (Bit.definable (hv.lift (e.comp f)) (((hi.lift f).mul (hr.lift (e.comp f))).add hj))

variable {z r V k c a l b : Fn Γ} {P : Γ.X → D → Prop} {C : Γ.X → D → D → Prop}

def Test2 (R : Ops D) (Γ : Ctx D) (C : Γ.X → D → D → Prop) : Prop :=
  ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {i j : Fn Δ},
    Num R Δ i → Num R Δ j → Pred R Δ (fun x => C (s x) (i x) (j x))

theorem Test2.lift (hp : Test2 R Γ C) (e : Ext Δ Γ s) :
    Test2 R Δ (fun x => C (s x)) :=
  fun {_ _} e' {_ _} => hp (e.comp e')

theorem Runs.defn (hz : Num R Γ z) (hr : Num R Γ r) (hl : Num R Γ l)
    (hC : Test2 R Γ C) (ha : Num R Γ a) (hv : Num R Γ V) (hk : Num R Γ k) :
    Pred R Γ (fun x => Runs R (z x) (r x) (l x) (C x) (a x) (V x) (k x)) := by
  unfold Runs
  apply hz.sharpAll
  intro Δ s e i hi
  apply (((hk.lift e).leS hi).neg).imp
  apply (hz.lift e).sharpEx
  intro Θ t f u hu
  have ef := e.comp f
  apply (Field.defn (hz.lift ef) (hr.lift ef) (hv.lift ef) (hi.lift f) hu).and
  apply (hz.lift ef).sharpEx
  intro Λ m g d hd
  have efg := ef.comp g
  have hi' := hi.lift (f.comp g)
  apply (hC efg ((ha.lift efg).add (hi'.mul (hl.lift efg))) hd).and
  exact Field.defn (hz.lift efg) (hr.lift efg) (hv.lift efg) hi'.succ ((hu.lift g).add hd)

theorem Stage.defn (hz : Num R Γ z) (hr : Num R Γ r) (hl : Num R Γ l)
    (hC : Test2 R Γ C) (ha : Num R Γ a) (hk : Num R Γ k) (hc : Num R Γ c) :
    Pred R Γ (fun x => Stage R (z x) (r x) (l x) (C x) (a x) (k x) (c x)) := by
  unfold Stage
  apply (hc.leS (hk.mul hl)).and
  apply hz.sharpEx
  intro Δ s e V hv
  exact (Runs.defn (hz.lift e) (hr.lift e) (hl.lift e) (hC.lift e)
    (ha.lift e) hv (hk.lift e)).and
    (Field.defn (hz.lift e) (hr.lift e) hv (hk.lift e) (hc.lift e))

theorem width.num (hr : Num R Γ r) (n : Nat) : Num R Γ (fun x => width R (r x) n) := by
  induction n with
  | zero => exact Num.one R Γ
  | succ n ih => exact hr.mul ih

theorem Tree.defn (hz : Num R Γ z) (hr : Num R Γ r) (hp : Test R Γ P) (n : Nat) :
    Test2 R Γ (fun x => Tree R (z x) (r x) (P x) n) := by
  induction n with
  | zero =>
    intro Δ s e a c ha hc
    exact ((hp e ha).and (hc.eqS (Num.one R Δ))).or
      ((hp e ha).neg.and (hc.eqS (Num.zero R Δ)))
  | succ n ih =>
    intro Δ s e a c ha hc
    exact Stage.defn (hz.lift e) (hr.lift e) ((width.num hr n).lift e)
      (ih.lift e) ha (hr.lift e) hc

theorem Count.defn (hz : Num R Γ z) (hb : Num R Γ b) (hr : Num R Γ r)
    (hp : Test R Γ P) (ha : Num R Γ a) (hc : Num R Γ c) :
    Pred R Γ (fun x => Count R (z x) (b x) (r x) (P x) (a x) (c x)) := by
  have h := hb.eqS (Num.one R Γ)
  have e : Ext Γ Γ (fun x => x) := ⟨Nat.le_refl _,fun h => h⟩
  exact (hc.leS hb).and ((h.and (Tree.defn hz hr hp 0 e ha hc)).or
    (h.neg.and (Tree.defn hz hr hp 4 e ha hc)))

end SIT.Sharp.LocalCount
