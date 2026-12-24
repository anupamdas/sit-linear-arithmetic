import SIT.SharpRow

/-!
# Sharp recurrence on packed fields

A tape of t numerical records in [0, |z|] needs t · ||z|| bits.
The transition defining row j+1 may depend on every row through j.
The invariant is a sharp test on the time and tape, with parameters.
The theorems require uniqueness and totality of the next value only
at stages satisfying the invariant.
-/

namespace SIT.Sharp
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ Δ : Ctx D} {σ : Val D} {x : Γ.X}
  {a w t z j d : D} {f : D → D → D → Prop}
  {T : Γ.X → D → D → D → Prop} {P : Γ.X → D → D → Prop}

abbrev InvDef (R : Ops D) (Γ : Ctx D) (P : Γ.X → D → D → Prop) := RuleDef R Γ P

def TransDef (R : Ops D) (Γ : Ctx D) (T : Γ.X → D → D → D → Prop) : Prop :=
  ∀ {Δ : Ctx D} {s : Δ.X → Γ.X}, Ext Δ Γ s → ∀ {j w d : Fn Δ},
    Num R Δ j → Num R Δ w → Num R Δ d → Pred R Δ (fun y => T (s y) (j y) (w y) (d y))

theorem TransDef.lift (h : TransDef R Γ T) {s : Δ.X → Γ.X} (e : Ext Δ Γ s) :
    TransDef R Δ (fun y => T (s y)) :=
  fun {_ _} e' {_ _ _} => h (e.comp e')

/-- A single bit of a proposed record. The only dependence on the tape
is in the given sharp transition. -/
private def RecordBit (R : Ops D) (z : D) (f : D → D → D → Prop) (j w i : D) : Prop :=
  ∃ d, R.le d (R.len z) ∧ f j w d ∧ Bit R d i

private def SlotBit (R : Ops D) (z : D) (f : D → D → D → Prop) (j w k q : D) : Prop :=
  ∃ i, R.le i (R.len (R.len z)) ∧ ¬ R.le (R.len (R.len z)) i ∧
    R.add (R.mul k (R.len (R.len z))) i = q ∧ RecordBit R z f j w i

def NextBit (R : Ops D) (z t : D) (f : D → D → D → Prop) (q w : D) : Prop :=
  ∃ j, R.le j (R.len z) ∧ ∃ k, R.le k (R.len z) ∧ R.add (R.succ j) k = t ∧
    SlotBit R z f j w k q

variable {u n : Fn Γ}

private theorem RecordBit.definable (hz : Num R Γ u) (hT : TransDef R Γ T)
    {j w i : Fn Γ} (hj : Num R Γ j) (hw : Num R Γ w) (hi : Num R Γ i) :
    Pred R Γ (fun y => RecordBit R (u y) (T y) (j y) (w y) (i y)) := by
  refine hz.sharpEx (F := fun y d => T y (j y) (w y) d ∧ Bit R d (i y)) ?_
  intro Δ s e d hd
  exact (hT e (hj.lift e) (hw.lift e) hd).and (Bit.definable hd (hi.lift e))

private theorem SlotBit.definable (hz : Num R Γ u) (hT : TransDef R Γ T)
    {j w k q : Fn Γ} (hj : Num R Γ j) (hw : Num R Γ w) (hk : Num R Γ k) (hq : Num R Γ q) :
    Pred R Γ (fun y => SlotBit R (u y) (T y) (j y) (w y) (k y) (q y)) := by
  refine hz.len.sharpEx (F := fun y i => ¬ R.le (R.len (R.len (u y))) i ∧
    R.add (R.mul (k y) (R.len (R.len (u y)))) i = q y ∧
    RecordBit R (u y) (T y) (j y) (w y) i) ?_
  intro Δ s e i hi
  exact ((hz.len.len.lift e).leS hi).neg.and
    (((((hk.mul hz.len.len).lift e).add hi).eqS (hq.lift e)).and
      (RecordBit.definable (hz.lift e) (hT.lift e) (hj.lift e) (hw.lift e) hi))

theorem NextBit.definable (hz : Num R Γ u) (ht : Num R Γ n) (hT : TransDef R Γ T) :
    RuleDef R Γ (fun y => NextBit R (u y) (n y) (T y)) := by
  intro Δ s e q w hq hw
  refine (hz.lift e).sharpEx (F := fun y j => ∃ k, R.le k (R.len (u (s y))) ∧
    R.add (R.succ j) k = n (s y) ∧ SlotBit R (u (s y)) (T (s y)) j (w y) k (q y)) ?_
  intro Θ r g j hj
  refine (hz.lift (e.comp g)).sharpEx (F := fun y k => R.add (R.succ (j y)) k = n (s (r y)) ∧
    SlotBit R (u (s (r y))) (T (s (r y))) (j y) (w (r y)) k (q (r y))) ?_
  intro Ψ a h k hk
  let l := g.comp h
  exact (((hj.succ.lift h).add hk).eqS (ht.lift (e.comp l))).and
    (SlotBit.definable (hz.lift (e.comp l)) (hT.lift (e.comp l)) (hj.lift h)
      (hw.lift l) hk (hq.lift l))

/-- Safety means that agreeing on all readings through j fixes the transition
at time j. It does not assume well-formed tapes. -/
def Prior (R : Ops D) (z t : D) (f : D → D → D → Prop) : Prop :=
  ∀ j w v, ¬ R.le t j → (∀ b c, R.le b j → (Row R z t w b c ↔ Row R z t v b c)) →
    ∀ d, f j w d ↔ f j v d

section
variable (H : R.Models 0)
include H

private theorem active {k : D} (h : R.add (R.succ j) k = t) : ¬ R.le t j :=
  fun bad => H.discrete.succ_gt j (H.discrete.trans
    ((H.discrete.le_iff _ _).mpr ⟨k,h⟩) bad)

theorem NextBit.causal (safe : Prior R z t f) :
    Causal R (R.mul t (R.len (R.len z))) (NextBit R z t f) := by
  intro q w v _
  have move (w v : D) (same : ∀ p, ¬ R.le p q → ¬ R.le (R.mul t (R.len (R.len z))) p →
      (Bit R w p ↔ Bit R v p)) (h : NextBit R z t f q w) : NextBit R z t f q v := by
    obtain ⟨j,hj,k,hk,g,i,ib,hi,e,d,bd,tr,bit⟩ := h
    subst q
    refine ⟨j,hj,k,hk,g,i,ib,hi,rfl,d,bd,?_,bit⟩
    refine (safe j w v (active H g) ?_ d).mp tr
    intro b c bj
    exact ⟨Row.transfer H g hi same bj,
      Row.transfer H g hi (fun p hp l => (same p hp l).symm) bj⟩
  intro same
  exact ⟨move w v same,move v w (fun p a b => (same p a b).symm)⟩

theorem NextBit.read (hw : Solves R (R.mul t (R.len (R.len z))) (NextBit R z t f) w)
    (max : R.le t (R.len z)) (hj : ¬ R.le t j)
    (bd : R.le d (R.len z)) (tr : f j w d)
    (un : ∀ e, R.le e (R.len z) → f j w e → e = d) : Row R z t w (R.succ j) d := by
  let h := H.discrete
  obtain ⟨k,g⟩ := (h.le_iff _ _).mp (h.discrete hj)
  have bk : R.le k (R.len z) := h.trans ((h.le_iff _ _).mpr
    ⟨R.succ j,(h.add_comm _ _).trans g⟩) max
  refine Or.inr ⟨h.succ_ne_zero _,bd,k,bk,g,H.len_mono bd,?_⟩
  intro i ib hi
  rw [hw.2 _ (Packed.before H hi (Row.slot_lt H (h.succ_ne_zero _) g))]
  constructor
  · rintro ⟨j',_,k',_,g',i',_,hi',e,d',bd',tr',bit⟩
    obtain ⟨rfl,rfl⟩ := Packed.address H hi' hi e
    have jj : j' = j := h.add_cancel (h.add_cancel (g'.trans g.symm))
    subst j'
    rw [un d' bd' tr'] at bit
    exact bit
  · intro bit
    exact ⟨j,h.trans ((h.total _ _).resolve_right hj) max,k,bk,g,i,ib,hi,rfl,d,bd,tr,bit⟩

end

/-- Synthesize a chronological trace using a sharp invariant on the tape. -/
theorem seqTrace (H : R.Models 0) {z t : Fn Γ} (hx : Γ.sat σ x)
    (hz : Num R Γ z) (ht : Num R Γ t) (hT : TransDef R Γ T) (hI : InvDef R Γ P)
    (max : R.le (t x) (R.len (z x)))
    (cap : R.le (R.mul (t x) (R.len (R.len (z x)))) (R.len a))
    (safe : Prior R (z x) (t x) (T x))
    (start : ∀ w, P x R.zero w)
    (step : ∀ j w, ¬ R.le (t x) j → P x j w → ∃ d, R.le d (R.len (z x)) ∧ T x j w d ∧
      (Row R (z x) (t x) w (R.succ j) d → P x (R.succ j) w) ∧
      ∀ e, R.le e (R.len (z x)) → T x j w e → e = d) :
    ∃ w, R.le (R.len w) (R.mul (t x) (R.len (R.len (z x)))) ∧
      (∀ j, R.le j (t x) → P x j w) ∧
      (∀ j, ¬ R.le (t x) j → ∃ d, Row R (z x) (t x) w (R.succ j) d ∧ T x j w d) := by
  let h := H.discrete
  obtain ⟨w,sol,_⟩ := bitRec H (F := fun y => NextBit R (z y) (t y) (T y)) hx
    (NextBit.definable hz ht hT) cap (NextBit.causal H safe)
  have advance (j : D) (lt : ¬ R.le (t x) j) (p : P x j w) :
      P x (R.succ j) w ∧ ∃ d, Row R (z x) (t x) w (R.succ j) d ∧ T x j w d := by
    obtain ⟨d,b,tr,go,un⟩ := step j w lt p
    have rd := NextBit.read H sol max lt b tr un
    exact ⟨go rd,d,rd,tr⟩
  let I : Γ.push.X → D → Prop := fun y j => R.le j (t y.1) → P y.1 j y.2
  have defI : Pred R Γ.push.push (fun y => I y.1 y.2) := by
    let e := Γ.ext.comp Γ.push.ext
    have hj := Num.last R Γ.push
    have hw := (Num.last R Γ).lift Γ.push.ext
    exact (hj.leS (ht.lift e)).imp (hI e hj hw)
  have base : I (x,w) R.zero := fun _ => start w
  have next (j : D) (ih : I (x,w) j) : I (x,w) (R.succ j) := by
    intro le
    have lt : ¬ R.le (t x) j := fun ge => h.succ_gt j (h.trans le ge)
    exact (advance j lt (ih ((h.total _ _).resolve_right lt))).1
  have all := Sharp.induct H (F := I) (Ctx.assign hx w) defI base next
  exact ⟨w,sol.1,all,fun j lt => (advance j lt (all j ((h.total _ _).resolve_right lt))).2⟩

/-- First-order accumulator version with zero initial value. -/
theorem accumulate (H : R.Models 0) {z t : Fn Γ} {Inv : Γ.X → D → D → Prop}
    (hx : Γ.sat σ x) (hz : Num R Γ z) (ht : Num R Γ t) (hT : TransDef R Γ T)
    (hI : InvDef R Γ Inv) (max : R.le (t x) (R.len (z x)))
    (cap : R.le (R.mul (t x) (R.len (R.len (z x)))) (R.len a))
    (start : Inv x R.zero R.zero)
    (step : ∀ j c, ¬ R.le (t x) j → Inv x j c → R.le c (R.len (z x)) →
      ∃ d, R.le d (R.len (z x)) ∧ T x j c d ∧ Inv x (R.succ j) d ∧
        ∀ e, R.le e (R.len (z x)) → T x j c e → e = d) :
    ∃ w, R.le (R.len w) (R.mul (t x) (R.len (R.len (z x)))) ∧
      (∀ j, R.le j (t x) → ∃ c, Row R (z x) (t x) w j c ∧ Inv x j c) ∧
      (∀ j c d, ¬ R.le (t x) j → Row R (z x) (t x) w j c →
        Row R (z x) (t x) w (R.succ j) d → T x j c d) := by
  let I : Γ.X → D → D → Prop := fun y j w =>
    ∃ c, R.le c (R.len (z y)) ∧ Row R (z y) (t y) w j c ∧ Inv y j c
  let U : Γ.X → D → D → D → Prop := fun y j w d =>
    ∃ c, R.le c (R.len (z y)) ∧ Row R (z y) (t y) w j c ∧ T y j c d
  have defI : InvDef R Γ I := by
    intro Δ s e j w hj hw
    refine (hz.lift e).sharpEx (F := fun y c =>
      Row R (z (s y)) (t (s y)) (w y) (j y) c ∧ Inv (s y) (j y) c) ?_
    intro Θ r g c hc
    exact (Row.definable (hz.lift (e.comp g)) (ht.lift (e.comp g))
      (hw.lift g) (hj.lift g) hc).and (hI (e.comp g) (hj.lift g) hc)
  have defU : TransDef R Γ U := by
    intro Δ s e j w d hj hw hd
    refine (hz.lift e).sharpEx (F := fun y c =>
      Row R (z (s y)) (t (s y)) (w y) (j y) c ∧ T (s y) (j y) c (d y)) ?_
    intro Θ r g c hc
    exact (Row.definable (hz.lift (e.comp g)) (ht.lift (e.comp g))
      (hw.lift g) (hj.lift g) hc).and (hT (e.comp g) (hj.lift g) hc (hd.lift g))
  have safe : Prior R (z x) (t x) (U x) := by
    intro j w v _ same d
    exact exists_congr fun c => and_congr_right fun _ =>
      and_congr_left fun _ => same j c (H.discrete.refl _)
  have base : ∀ w, I x R.zero w := fun w =>
    ⟨_,H.discrete.least _,Row.zero _ _ _ w,start⟩
  obtain ⟨w,capw,inv,reads⟩ := seqTrace H hx hz ht defU defI max cap safe base (by
    intro j w lt ih
    obtain ⟨c,b,rd,p⟩ := ih
    obtain ⟨d,bd,tr,next,un⟩ := step j c lt p b
    refine ⟨d,bd,⟨c,b,rd,tr⟩,fun h => ⟨d,bd,h,next⟩,?_⟩
    rintro e be ⟨c',_,r',u⟩
    cases rd.unique H r'
    exact un e be u)
  refine ⟨w,capw,?_,?_⟩
  · intro j l
    obtain ⟨c,_,rd,p⟩ := inv j l
    exact ⟨c,rd,p⟩
  · intro j c d lt rc rd
    obtain ⟨d',rd',c',_,rc',tr⟩ := reads j lt
    cases rc.unique H rc'
    cases rd.unique H rd'
    exact tr

end SIT.Sharp
