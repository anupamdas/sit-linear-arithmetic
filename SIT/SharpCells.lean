import SIT.SharpFill

/-!
# Causal recursion for fixed-width cells

Cell positions increase chronologically from zero. A right-to-left
packing at width |u| bits makes earlier cells available at the high
end of a single number. The independent parameter |z| bounds positions
and values, so the width can remain a standard constant throughout.
On a malformed prefix the prescription may be empty or ambiguous.
-/
namespace SIT.Sharp
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ : Ctx D} {σ : Val D} {x : Γ.X}
    {z u n w v i j d e a k l : D} {f : D → D → D → Prop}
    {T : Γ.X → D → D → D → Prop}

def Cell (R : Ops D) (z u n w i d : D) : Prop :=
  R.le d (R.len z) ∧ ∃ k, R.le k (R.len z) ∧ R.add (R.succ i) k = n ∧
    Packed R w (R.len u) k d

theorem Cell.definable {z u n w i d : Fn Γ} (hz : Num R Γ z) (hu : Num R Γ u)
    (hn : Num R Γ n) (hw : Num R Γ w) (hi : Num R Γ i) (hd : Num R Γ d) :
    Pred R Γ (fun y => Cell R (z y) (u y) (n y) (w y) (i y) (d y)) := by
  unfold Cell
  apply (hd.leS hz.len).and
  apply hz.sharpEx
  intro Δ s g k hk
  exact (((hi.succ.lift g).add hk).eqS (hn.lift g)).and
    (Packed.definable (hw.lift g) (hu.lift g) hk (hd.lift g))

theorem Cell.fits (h : Cell R z u n w i d) : R.le (R.len d) (R.len u) := by
  obtain ⟨_,_,_,_,p⟩ := h
  exact p.1

theorem Cell.unique (H : R.Models 0) (h : Cell R z u n w i d) (g : Cell R z u n w i e) :
    d = e := by
  obtain ⟨_,p,_,a,b⟩ := h
  obtain ⟨_,q,_,c,f⟩ := g
  rw [H.discrete.add_comm] at a c
  cases H.discrete.add_cancel (a.trans c.symm)
  exact b.unique H f

theorem Cell.transfer (H : R.Models 0) (eq : R.add (R.succ i) k = n)
    (hl : ¬ R.le (R.len u) l)
    (same : ∀ q, ¬ R.le q (R.add (R.mul k (R.len u)) l) →
      ¬ R.le (R.mul n (R.len u)) q → (Bit R w q ↔ Bit R v q))
    (lt : ¬ R.le i j) (rd : Cell R z u n w j d) : Cell R z u n v j d := by
  let h := H.discrete
  obtain ⟨bd,p,bp,g,f⟩ := rd
  have kp : ¬ R.le p k := by
    intro le
    have bad := h.trans ((h.add_le _ _ p).mp (h.discrete lt))
      (show R.le (R.add i p) (R.add i k) from by
        rw [h.add_comm i p,h.add_comm i k]
        exact (h.add_le p k i).mp le)
    rw [g, ←eq] at bad
    exact h.succ_gt i ((h.add_le _ _ _).mpr bad)
  refine ⟨bd,p,bp,g,f.1,?_⟩
  intro q hq bl
  exact (same _ (Packed.before_bit H hl kp)
    (Packed.before H bl (Row.slot_lt H (h.succ_ne_zero _) g))).symm.trans (f.2 q hq bl)

/-- A valid token prescription can inspect previous cells of an arbitrary
candidate tape, including their possible failure to decode. -/
def CellPrior (R : Ops D) (z u n : D) (f : D → D → D → Prop) :=
  ∀ i w v, ¬ R.le n i →
    (∀ j d, ¬ R.le i j → (Cell R z u n w j d ↔ Cell R z u n v j d)) →
    ∀ d, f i w d ↔ f i v d

namespace Cell

def Wanted (R : Ops D) (z u n : D) (f : D → D → D → Prop) (q w : D) :=
  ∃ i, R.le i (R.len z) ∧ ∃ k, R.le k (R.len z) ∧ R.add (R.succ i) k = n ∧
    ∃ l, R.le l (R.len u) ∧ ¬ R.le (R.len u) l ∧ R.add (R.mul k (R.len u)) l = q ∧
      ∃ d, R.le d (R.len z) ∧ f i w d ∧ Bit R d l

theorem Wanted.definable {z u n : Fn Γ}
    (hz : Num R Γ z) (hu : Num R Γ u) (hn : Num R Γ n) (hT : TransDef R Γ T) :
    RuleDef R Γ (fun y => Wanted R (z y) (u y) (n y) (T y)) := by
  intro Δ s b q w hq hw
  unfold Wanted
  apply (hz.lift b).sharpEx
  intro Θ r c i hi
  apply (hz.lift (b.comp c)).sharpEx
  intro Ψ p g k hk
  let h := c.comp g
  apply (((hi.succ.lift g).add hk).eqS (hn.lift (b.comp h))).and
  apply (hu.lift (b.comp h)).sharpEx
  intro Ω v m l hl
  let y := h.comp m
  have width := hu.len.lift (b.comp y)
  apply (width.leS hl).neg.and
  apply ((((hk.lift m).mul width).add hl).eqS (hq.lift y)).and
  apply (hz.lift (b.comp y)).sharpEx
  intro Φ r' a d hd
  exact (hT ((b.comp y).comp a) (hi.lift (g.comp (m.comp a))) (hw.lift (y.comp a)) hd).and
    (Bit.definable hd (hl.lift a))

theorem Wanted.causal (H : R.Models 0) (safe : CellPrior R z u n f) :
    Causal R (R.mul n (R.len u)) (Wanted R z u n f) := by
  intro q w v _
  have move (w v : D) (same : ∀ p, ¬ R.le p q → ¬ R.le (R.mul n (R.len u)) p →
      (Bit R w p ↔ Bit R v p)) (h : Wanted R z u n f q w) : Wanted R z u n f q v := by
    obtain ⟨i,bi,k,bk,g,l,lb,hl,e,d,bd,tr,bit⟩ := h
    subst q
    refine ⟨i,bi,k,bk,g,l,lb,hl,rfl,d,bd,?_,bit⟩
    have lt : ¬ R.le n i := fun bad => H.discrete.succ_gt i (H.discrete.trans
      ((H.discrete.le_iff _ _).mpr ⟨k,g⟩) bad)
    refine (safe i w v lt ?_ d).mp tr
    intro j c lj
    exact ⟨Cell.transfer H g hl same lj,Cell.transfer H g hl
      (fun p hp b => (same p hp b).symm) lj⟩
  intro same
  exact ⟨move w v same,move v w (fun p a b => (same p a b).symm)⟩

theorem Wanted.read (H : R.Models 0) (hw : Solves R (R.mul n (R.len u)) (Wanted R z u n f) w)
    (max : R.le n (R.len z)) (hi : ¬ R.le n i)
    (bd : R.le d (R.len z)) (fits : R.le (R.len d) (R.len u)) (tr : f i w d)
    (un : ∀ e, R.le e (R.len z) → f i w e → e = d) : Cell R z u n w i d := by
  let h := H.discrete
  obtain ⟨k,g⟩ := (h.le_iff _ _).mp (h.discrete hi)
  have bk : R.le k (R.len z) := h.trans ((h.le_iff _ _).mpr
    ⟨R.succ i,(h.add_comm _ _).trans g⟩) max
  refine ⟨bd,k,bk,g,fits,?_⟩
  intro l lb hl
  rw [hw.2 _ (Packed.before H hl (Row.slot_lt H (h.succ_ne_zero _) g))]
  constructor
  · rintro ⟨i',_,k',_,g',l',_,hl',e,d',bd',tr',bit⟩
    obtain ⟨rfl,rfl⟩ := Packed.address H hl' hl e
    have ii : i' = i := h.add_cancel (h.add_cancel (g'.trans g.symm))
    subst i'
    rw [un d' bd' tr'] at bit
    exact bit
  · intro bit
    exact ⟨i,h.trans ((h.total _ _).resolve_right hi) max,k,bk,g,l,lb,hl,rfl,d,bd,tr,bit⟩

end Cell

/-- Chronological fixed-width recursion. The partial prescription may
be ill-behaved on malformed input. On every prefix admitting an answer
in the alphabet, the constructed tape follows the prescription. -/
theorem cellTape (H : R.Models 0) {z u n : Fn Γ}
    (hx : Γ.sat σ x) (hz : Num R Γ z) (hu : Num R Γ u) (hn : Num R Γ n)
    (hT : TransDef R Γ T) (small : R.le (n x) (R.len (z x)))
    (cap : R.le (R.mul (n x) (R.len (u x))) (R.len a))
    (safe : CellPrior R (z x) (u x) (n x) (T x)) :
    ∃ w, R.le (R.len w) (R.mul (n x) (R.len (u x))) ∧
      ∀ i, ¬ R.le (n x) i → ∃ d, Cell R (z x) (u x) (n x) w i d ∧
        ((∃ e, R.le e (R.len (z x)) ∧ R.le (R.len e) (R.len (u x)) ∧ T x i w e) →
          T x i w d) := by
  let S := fun y i w d => R.le (R.len d) (R.len (u y)) ∧ T y i w d
  let F := fun y i w => Selected R (z y) (S y i w)
  have defF : TransDef R Γ F := by
    intro Δ s e i w d hi hw hd
    apply Selected.definable (F := fun y => S (s y) (i y) (w y)) (hz.lift e) hd
    intro Θ v g b hb
    exact (hb.len.leS (hu.len.lift (e.comp g))).and
      (hT (e.comp g) (hi.lift g) (hw.lift g) hb)
  have prior : CellPrior R (z x) (u x) (n x) (F x) :=
    fun i w v lt same _ => Selected.transfer fun e =>
      and_congr Iff.rfl (safe i w v lt same e)
  obtain ⟨w,sol,_⟩ := bitRec H
    (F := fun y => Cell.Wanted R (z y) (u y) (n y) (F y))
    hx (Cell.Wanted.definable hz hu hn defF) cap (Cell.Wanted.causal H prior)
  refine ⟨w,sol.1,?_⟩
  intro i lt
  let g := Γ.ext.comp (Γ.push.ext.comp Γ.push.push.ext)
  have hi := (Num.last R Γ).lift (Γ.push.ext.comp Γ.push.push.ext)
  have hw := (Num.last R Γ.push).lift Γ.push.push.ext
  have hd := Num.last R Γ.push.push
  obtain ⟨d,bd,h⟩ := Selected.total H (Γ := Γ.push.push)
    (F := fun y => S y.1.1 y.1.2 y.2)
    (Ctx.assign (Ctx.assign hx i) w)
    ((hd.len.leS (hu.len.lift g)).and (hT g hi hw hd)) (z x)
  have fits : R.le (R.len d) (R.len (u x)) := by
    rcases h with ⟨⟨r,_⟩,_⟩|⟨rfl,_⟩
    · exact r
    · rw [H.len_zero]; exact H.discrete.least _
  exact ⟨d,Cell.Wanted.read H sol small lt bd fits h
    (fun e be p => Selected.unique H be bd p h),fun yes => (h.some_value yes).2⟩

end SIT.Sharp
