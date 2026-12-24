import SIT.SharpIndexed

/-!
# The second tape over a sorted literal index

A record occupying [p,q+1) receives the interval [c·p,c·(q+1)).
The rule for a cell receives a source index, the literal length, the
description tape and a local offset. The supplied rule may read any
previous complete interval, including all shorter literal keys. It
must be invariant under literal equality of source slots.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ Δ : Ctx D} {σ : Val D} {x : Γ.X}
    {z sep n Z u c w i a p q j b s t k r d : D} {K W : Test D} {L : Letters D}

abbrev Entry (D : Type) := D → D → D → D → D → Prop

def EntryDef (R : Ops D) (Γ : Ctx D) (F : Γ.X → Entry D) :=
  ∀ {Δ : Ctx D} {g : Δ.X → Γ.X}, Ext Δ Γ g → ∀ {i a w k d : Fn Δ},
    Num R Δ i → Num R Δ a → Num R Δ w → Num R Δ k → Num R Δ d →
      Pred R Δ (fun y => F (g y) (i y) (a y) (w y) (k y) (d y))

theorem EntryDef.lift {F : Γ.X → Entry D} (h : EntryDef R Γ F)
    {g : Δ.X → Γ.X} (e : Ext Δ Γ g) : EntryDef R Δ (fun y => F (g y)) :=
  fun {_ _} v {_ _ _ _ _} => h (e.comp v)

def Slot (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D)
    (i a p q : D) := K i a ∧ ¬ R.le (R.succ n) q ∧ Record R z sep L W i a p q

theorem Slot.defn {z sep n : Fn Γ} {K W : Γ.X → Test D} {L : Γ.X → Letters D}
    (hz : Num R Γ z) (hs : Num R Γ sep) (hn : Num R Γ n)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L) (hW : RuleDef R Γ W) :
    QuadDef R Γ (fun y => Slot R (z y) (sep y) (n y) (K y) (L y) (W y)) := by
  intro Δ g e i a p q hi ha hp hq
  exact (hK e hi ha).and (((hn.succ.lift e).leS hq).neg.and
    (Record.defn (hz.lift e) (hs.lift e) (hL.lift e) (hW.lift e) hi ha hp hq))

theorem Indexed.slot (h : Indexed R z sep n K L W) (key : K i a) :
    ∃ p q, Slot R z sep n K L W i a p q := by
  obtain ⟨p,_,q,_,lt,r⟩ := h.covers key
  exact ⟨p,q,key,lt,r⟩

namespace Slot

theorem bounds (H : R.Models 0) (idx : Indexed R z sep n K L W)
    (h : Slot R z sep n K L W i a p q) :
    R.le i (R.len z) ∧ R.le a (R.len z) ∧ R.le p (R.len z) ∧ R.le q (R.len z) := by
  have top := H.discrete.trans ((H.discrete.total _ _).resolve_right h.2.1) idx.small
  exact ⟨(idx.raw.small h.1).1,(idx.raw.small h.1).2,H.discrete.trans h.2.2.1.1 top,top⟩

theorem length (H : R.Models 0) (h : Slot R z sep n K L W i a p q) (c : D) :
    R.add (R.mul c p) (R.mul c (R.succ a)) = R.mul c (R.succ q) := by
  rw [← H.discrete.mul_add,Functional.Ops.succ,← H.discrete.add_assoc,h.2.2.2.2.1]
  rfl

theorem bound (H : R.Models 0) (h : Slot R z sep n K L W i a p q) (c : D) :
    R.le (R.mul c (R.succ q)) (R.mul c (R.succ n)) :=
  mul_l H c (H.discrete.discrete h.2.1)

theorem inside (H : R.Models 0) (h : Slot R z sep n K L W i a p q)
    (lt : ¬ R.le (R.mul c (R.succ a)) k) :
    ¬ R.le (R.mul c (R.succ q)) (R.add (R.mul c p) k) := by
  intro le
  rw [← h.length H, H.discrete.add_comm (R.mul c p) _, H.discrete.add_comm (R.mul c p) k] at le
  exact lt ((H.discrete.add_le ..).mpr le)

theorem before (H : R.Models 0) (idx : Indexed R z sep n K L W)
    (h : Slot R z sep n K L W i a p q) (g : Slot R z sep n K L W j b s t)
    (short : ¬ R.le a b) (c : D) :
    R.le (R.mul c (R.succ t)) (R.mul c p) :=
  mul_l H c (H.discrete.discrete (idx.earlier H h.2.1 g.2.1 h.1 h.2.2 g.1 g.2.2 short))

/-- Overlapping writes refer to exactly the same literal and local offset. -/
theorem overlap (H : R.Models 0) (idx : Indexed R z sep n K L W)
    (h : Slot R z sep n K L W i a p q) (g : Slot R z sep n K L W j b s t)
    (lh : ¬ R.le (R.mul c (R.succ q)) r) (lg : ¬ R.le (R.mul c (R.succ t)) r)
    {k' : D} (eh : R.add (R.mul c p) k = r) (eg : R.add (R.mul c s) k' = r) :
    a = b ∧ k = k' ∧ Same R z L a i j := by
  let h' := H.discrete
  have qt : q = t := h'.antisymm
    (Classical.byContradiction fun lt => lg (h'.trans
      (mul_l H c (h'.discrete (idx.disjoint H g.2.1 g.2.2 h.2.2 lt)))
      ((h'.le_iff _ _).mpr ⟨_,eh⟩)))
    (Classical.byContradiction fun lt => lh (h'.trans
      (mul_l H c (h'.discrete (idx.disjoint H h.2.1 h.2.2 g.2.2 lt)))
      ((h'.le_iff _ _).mpr ⟨_,eg⟩)))
  subst t
  cases h.2.2.1.unique H g.2.2.1
  have ab : a = b := by
    have e := h.2.2.2.2.1.trans g.2.2.2.2.1.symm
    rw [h'.add_comm _ a,h'.add_comm _ b] at e
    exact h'.add_cancel e
  subst b
  rw [h'.add_comm] at eh eg
  exact ⟨rfl,h'.add_cancel (eh.trans eg.symm),idx.equal H h.1 g.1 h.2.2 g.2.2⟩

end Slot

/-- Before a slot may be inspected, only positions strictly below
its start in the description tape are available. -/
def EntryPrior (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D)
    (Z u c : D) (F : Entry D) :=
  ∀ i a p q, Slot R z sep n K L W i a p q → ∀ w v,
    (∀ s d, ¬ R.le (R.mul c p) s →
      (Cell R Z u (R.mul c (R.succ n)) w s d ↔ Cell R Z u (R.mul c (R.succ n)) v s d)) →
    ∀ k d, F i a w k d ↔ F i a v k d

def EntryLiteral (R : Ops D) (z : D) (K : Test D) (L : Letters D) (F : Entry D) :=
  ∀ i j a, K i a → K j a → Same R z L a i j →
    ∀ w k d, F i a w k d ↔ F j a w k d

def IssueEntry (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D)
    (Z c : D) (F : Entry D) (r w d : D) :=
  ∃ i, R.le i (R.len z) ∧ ∃ a, R.le a (R.len z) ∧ ∃ p, R.le p (R.len z) ∧
    ∃ q, R.le q (R.len z) ∧ Slot R z sep n K L W i a p q ∧ ¬ R.le (R.mul c (R.succ q)) r ∧
      ∃ k, R.le k (R.len Z) ∧ R.add (R.mul c p) k = r ∧ F i a w k d

theorem IssueEntry.defn {z sep n Z c : Fn Γ} {K W : Γ.X → Test D}
    {L : Γ.X → Letters D} {F : Γ.X → Entry D}
    (hz : Num R Γ z) (hs : Num R Γ sep) (hn : Num R Γ n)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L) (hW : RuleDef R Γ W)
    (hZ : Num R Γ Z) (hc : Num R Γ c) (hF : EntryDef R Γ F) :
    TransDef R Γ (fun y => IssueEntry R (z y) (sep y) (n y) (K y) (L y) (W y) (Z y) (c y) (F y)) := by
  intro Δ s e r w d hr hw hd
  unfold IssueEntry
  apply (hz.lift e).sharpEx
  intro Δ₁ _ e₁ i hi
  apply (hz.lift (e.comp e₁)).sharpEx
  intro Δ₂ _ e₂ a ha
  apply (hz.lift (e.comp (e₁.comp e₂))).sharpEx
  intro Δ₃ _ e₃ p hp
  apply (hz.lift (e.comp (e₁.comp (e₂.comp e₃)))).sharpEx
  intro Δ₄ _ e₄ q hq
  let f := e₃.comp e₄
  let g := e₂.comp f
  let l := e₁.comp g
  let h := e.comp l
  apply (Slot.defn hz hs hn hK hL hW h (hi.lift g) (ha.lift f) (hp.lift e₄) hq).and
  apply (((hc.lift h).mul hq.succ).leS (hr.lift l)).neg.and
  apply (hZ.lift h).sharpEx
  intro Δ₅ _ e₅ k hk
  exact (((((hc.lift h).mul (hp.lift e₄)).lift e₅).add hk).eqS (hr.lift (l.comp e₅))).and
    (hF (h.comp e₅) (hi.lift (g.comp e₅)) (ha.lift (f.comp e₅)) (hw.lift (l.comp e₅))
      hk (hd.lift (l.comp e₅)))

variable {F : Entry D}

theorem IssueEntry.prior (H : R.Models 0) (safe : EntryPrior R z sep n K L W Z u c F) :
    CellPrior R Z u (R.mul c (R.succ n)) (IssueEntry R z sep n K L W Z c F) := by
  intro r w v _ same d
  unfold IssueEntry
  refine exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun a => and_congr_right fun _ =>
    exists_congr fun p => and_congr_right fun _ =>
    exists_congr fun q => and_congr_right fun _ =>
      and_congr_right fun h => and_congr_right fun _ =>
    exists_congr fun k => and_congr_right fun _ => and_congr_right fun eq => ?_
  exact safe i a p q h w v (fun j b lt => same j b fun le => lt
    (H.discrete.trans ((H.discrete.le_iff _ _).mpr ⟨k,eq⟩) le)) k d

theorem IssueEntry.atSlot (H : R.Models 0) (idx : Indexed R z sep n K L W)
    (small : R.le (R.mul c (R.succ n)) (R.len Z)) (lit : EntryLiteral R z K L F)
    (h : Slot R z sep n K L W i a p q) (lt : ¬ R.le (R.mul c (R.succ a)) k) :
    IssueEntry R z sep n K L W Z c F (R.add (R.mul c p) k) w d ↔ F i a w k d := by
  have inside := h.inside H lt
  constructor
  · rintro ⟨j,_,b,_,s,_,t,_,g,lg,k',_,eg,tr⟩
    obtain ⟨rfl,rfl,same⟩ := Slot.overlap H idx h g inside lg rfl eg
    exact (lit _ _ _ h.1 g.1 same _ _ _).mpr tr
  · intro tr
    obtain ⟨bi,ba,bp,bq⟩ := h.bounds H idx
    have cap := H.discrete.trans ((H.discrete.total _ _).resolve_right inside)
      (H.discrete.trans (h.bound H c) small)
    exact ⟨_,bi,_,ba,_,bp,_,bq,h,inside,k,H.discrete.trans
      ((H.discrete.le_iff _ _).mpr ⟨_,H.discrete.add_comm ..⟩) cap,rfl,tr⟩

/-- A completed tape follows the rule whenever the rule admits a
bounded answer at that local offset. No validity hypothesis is needed
on malformed earlier slots. -/
def Described (R : Ops D) (z sep n : D) (K : Test D) (L : Letters D) (W : Test D)
    (Z u c : D) (F : Entry D) (w : D) :=
  ∀ i a p q, Slot R z sep n K L W i a p q → ∀ k, ¬ R.le (R.mul c (R.succ a)) k →
    ∃ d, Cell R Z u (R.mul c (R.succ n)) w (R.add (R.mul c p) k) d ∧
      ((∃ e, R.le e (R.len Z) ∧ R.le (R.len e) (R.len u) ∧ F i a w k e) → F i a w k d)

theorem Described.forces (tape : Described R z sep n K L W Z u c F w)
    (h : Slot R z sep n K L W i a p q) (lt : ¬ R.le (R.mul c (R.succ a)) k)
    (size : R.le d (R.len Z)) (fits : R.le (R.len d) (R.len u))
    (tr : F i a w k d) (un : ∀ e, F i a w k e → e = d) :
    Cell R Z u (R.mul c (R.succ n)) w (R.add (R.mul c p) k) d := by
  obtain ⟨e,read,law⟩ := tape i a p q h k lt
  exact un e (law ⟨d,size,fits,tr⟩) ▸ read

theorem describe (H : R.Models 0) {z sep n Z u c : Fn Γ} {K W : Γ.X → Test D}
    {L : Γ.X → Letters D} {F : Γ.X → Entry D} {v : D}
    (hx : Γ.sat σ x) (hz : Num R Γ z) (hs : Num R Γ sep) (hn : Num R Γ n)
    (hK : RuleDef R Γ K) (hL : TransDef R Γ L) (hW : RuleDef R Γ W)
    (hZ : Num R Γ Z) (hu : Num R Γ u) (hc : Num R Γ c) (hF : EntryDef R Γ F)
    (idx : Indexed R (z x) (sep x) (n x) (K x) (L x) (W x))
    (small : R.le (R.mul (c x) (R.succ (n x))) (R.len (Z x)))
    (cap : R.le (R.mul (R.mul (c x) (R.succ (n x))) (R.len (u x))) (R.len v))
    (safe : EntryPrior R (z x) (sep x) (n x) (K x) (L x) (W x) (Z x) (u x) (c x) (F x))
    (lit : EntryLiteral R (z x) (K x) (L x) (F x)) :
    ∃ w, R.le (R.len w) (R.mul (R.mul (c x) (R.succ (n x))) (R.len (u x))) ∧
      Described R (z x) (sep x) (n x) (K x) (L x) (W x) (Z x) (u x) (c x) (F x) w := by
  obtain ⟨w,bound,read⟩ := cellTape H
    (T := fun y => IssueEntry R (z y) (sep y) (n y) (K y) (L y) (W y) (Z y) (c y) (F y))
    hx hZ hu (hc.mul hn.succ) (IssueEntry.defn hz hs hn hK hL hW hZ hc hF)
    small cap (IssueEntry.prior H safe)
  refine ⟨w,bound,?_⟩
  intro i a p q h k lt
  have inside := h.inside H lt
  obtain ⟨d,actual,request⟩ := read _ (fun bad => inside (H.discrete.trans (h.bound H _) bad))
  refine ⟨d,actual,?_⟩
  rintro ⟨e,sz,fit,tr⟩
  exact (IssueEntry.atSlot H idx small lit h lt).mp
    (request ⟨_,sz,fit,(IssueEntry.atSlot H idx small lit h lt).mpr tr⟩)

end SIT.Sharp.Queue
