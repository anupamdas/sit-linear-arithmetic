import SIT.SharpSplit

/-! # Sharp induction on a fixed bisection trace -/
namespace SIT.Sharp.Split
open FragBuss FragDef Semantics
variable {D : Type} {R : Ops D} {Γ Δ : Ctx D} {x : Γ.X} {σ : Val D}
    {z m k a b t : Fn Γ} {J : Γ.X → D → D → Prop}
    {E C L U : Γ.X → D → D → D → Prop}

def TDef (R : Ops D) (Γ : Ctx D) (F : Γ.X → D → D → D → Prop) :=
  ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {t i c : Fn Δ},
    Num R Δ t → Num R Δ i → Num R Δ c → Pred R Δ (fun y => F (r y) (t y) (i y) (c y))

theorem TDef.lift (h : TDef R Γ E) {r : Δ.X → Γ.X} (e : Ext Δ Γ r) :
    TDef R Δ (fun y => E (r y)) :=
  fun {_ _} f {_ _ _} => h (e.comp f)

theorem TDef.atLevel (h : TDef R Γ E) (ht : Num R Γ t) :
    RuleDef R Γ (fun y => E y (t y)) :=
  fun {_ _} f {_ _} => h f (ht.lift f)

theorem hitDef (hz : Num R Γ z) (dj : RuleDef R Γ J)
    (ha : Num R Γ a) (hb : Num R Γ b) :
    TestDef R Γ (fun y => hit R (z y) (J y) (a y) (b y)) := by
  intro Δ r e i hi
  refine (hz.lift e).sharpEx (F := fun y u =>
    J (r y) (i y) u ∧ R.le (a (r y)) u ∧ ¬R.le (b (r y)) u) ?_
  intro Θ s f u hu
  have g := e.comp f
  exact (dj g (hi.lift f) hu).and (((ha.lift g).leS hu).and ((hb.lift g).leS hu).neg)

def clip (R : Ops D) (z : D) (A : D → D → Prop) (s c : D) : Prop :=
  R.le c (R.len z) ∧ A s c

private def Law (R : Ops D) (z m : D) (P : D → Prop) (A : D → D → Prop) :=
  A R.zero R.zero ∧ ∀ s, R.le s (R.len z) → R.le s m →
    ∃ c, R.le c (R.len z) ∧ A s c ∧ R.le c s ∧
      ∀ d, R.le d (R.len z) → (A s d → c = d) ∧
        (¬R.le m s → A (R.succ s) d → (P s ∧ d = R.succ c) ∨ (¬P s ∧ d = c))

private theorem Law.definable {A : Γ.X → D → D → Prop} {P : Γ.X → D → Prop}
    (hz : Num R Γ z) (hm : Num R Γ m) (dp : TestDef R Γ P) (da : RuleDef R Γ A) :
    Pred R Γ (fun y => Law R (z y) (m y) (P y) (A y)) := by
  let id' : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  refine (da id' (Num.zero R Γ) (Num.zero R Γ)).and
    (hz.sharpAll (F := fun y s => R.le s (m y) →
      ∃ c, R.le c (R.len (z y)) ∧ A y s c ∧ R.le c s ∧
        ∀ d, R.le d (R.len (z y)) → (A y s d → c = d) ∧
          (¬R.le (m y) s → A y (R.succ s) d →
            (P y s ∧ d = R.succ c) ∨ (¬P y s ∧ d = c))) ?_)
  intro Δ r e s hs
  refine (hs.leS (hm.lift e)).imp ((hz.lift e).sharpEx (F := fun y c =>
    A (r y) (s y) c ∧ R.le c (s y) ∧ ∀ d, R.le d (R.len (z (r y))) →
      (A (r y) (s y) d → c = d) ∧ (¬R.le (m (r y)) (s y) → A (r y) (R.succ (s y)) d →
        (P (r y) (s y) ∧ d = R.succ c) ∨ (¬P (r y) (s y) ∧ d = c))) ?_)
  intro Θ u f c hc
  let g := e.comp f
  refine (da g (hs.lift f) hc).and ((hc.leS (hs.lift f)).and
    ((hz.lift g).sharpAll (F := fun y d =>
      (A (r (u y)) (s (u y)) d → c y = d) ∧
      (¬R.le (m (r (u y))) (s (u y)) → A (r (u y)) (R.succ (s (u y))) d →
        (P (r (u y)) (s (u y)) ∧ d = R.succ (c y)) ∨
        (¬P (r (u y)) (s (u y)) ∧ d = c y))) ?_))
  intro Ξ v h d hd
  let l := g.comp h
  have i := hs.lift (f.comp h)
  have j := hc.lift h
  have p := dp l i
  exact ((da l i hd).imp (j.eqS hd)).and (((hm.lift l).leS i).neg.imp
    ((da l i.succ hd).imp ((p.and (hd.eqS j.succ)).or (p.neg.and (hd.eqS j)))))

section
variable (H : R.Models 0) {P : D → Prop} {A B : D → D → Prop} {n M : D}
include H

private theorem readLaw (small : R.le M (R.len n)) (h : Law R n M P A) :
    PrefixLaw R M P (clip R n A) := by
  constructor
  · intro s l
    obtain ⟨c,sb,a,_⟩ := h.2 s (H.discrete.trans l small) l
    exact ⟨c,sb,a⟩
  · intro s c d l a b
    obtain ⟨_,_,_,_,u⟩ := h.2 s (H.discrete.trans l small) l
    exact ((u c a.1).1 a.2).symm.trans ((u d b.1).1 b.2)
  · intro s c l a
    obtain ⟨_,_,_,v,u⟩ := h.2 s (H.discrete.trans l small) l
    exact (u c a.1).1 a.2 ▸ v
  · exact ⟨H.discrete.least _,h.1⟩
  · intro s c d l a b
    have lt := (H.discrete.total s M).resolve_right l
    obtain ⟨_,_,_,_,u⟩ := h.2 s (H.discrete.trans lt small) lt
    rw [← (u c a.1).1 a.2]
    exact (u d b.1).2 l b.2

private theorem makeLaw (h : PrefixLaw R M P A) (e : Agrees R M A B) :
    Law R n M P B := by
  refine ⟨(e _ (H.discrete.least _) _).mp h.zero,?_⟩
  intro s sm l
  obtain ⟨c,a⟩ := h.total _ l
  refine ⟨c,H.discrete.trans (h.bound l a) sm,(e s l c).mp a,h.bound l a,?_⟩
  intro d _
  exact ⟨fun b => h.unique l a ((e s l d).mpr b),fun lt b =>
    h.step lt a ((e _ (H.discrete.discrete lt) _).mpr b)⟩
end

private def Good (R : Ops D) (z m k : D) (J : D → D → Prop)
    (E C : D → D → D → Prop) (t : D) :=
  ∃ a, R.le a (R.len z) ∧ ∃ b, R.le b (R.len z) ∧
    E t a b ∧ R.le a b ∧ R.le b k ∧ R.le b (R.add a (R.succ (R.msp k t))) ∧
    Law R z m (hit R z J a b) (C t) ∧
    ∃ c, R.le c (R.len z) ∧ C t m c ∧ ¬R.le (R.add a c) b

private theorem Good.definable (hz : Num R Γ z) (hm : Num R Γ m) (hk : Num R Γ k)
    (dj : RuleDef R Γ J) (de : TDef R Γ E) (dc : TDef R Γ C) (ht : Num R Γ t) :
    Pred R Γ (fun y => Good R (z y) (m y) (k y) (J y) (E y) (C y) (t y)) := by
  refine hz.sharpEx (F := fun y a => ∃ b, R.le b (R.len (z y)) ∧
    E y (t y) a b ∧ R.le a b ∧ R.le b (k y) ∧ R.le b (R.add a (R.succ (R.msp (k y) (t y)))) ∧
    Law R (z y) (m y) (hit R (z y) (J y) a b) (C y (t y)) ∧
    ∃ c, R.le c (R.len (z y)) ∧ C y (t y) (m y) c ∧ ¬R.le (R.add a c) b) ?_
  intro Δ r e a ha
  refine (hz.lift e).sharpEx (F := fun y b =>
    E (r y) (t (r y)) (a y) b ∧ R.le (a y) b ∧ R.le b (k (r y)) ∧
    R.le b (R.add (a y) (R.succ (R.msp (k (r y)) (t (r y))))) ∧
    Law R (z (r y)) (m (r y)) (hit R (z (r y)) (J (r y)) (a y) b) (C (r y) (t (r y))) ∧
    ∃ c, R.le c (R.len (z (r y))) ∧ C (r y) (t (r y)) (m (r y)) c ∧ ¬R.le (R.add (a y) c) b) ?_
  intro Θ s f b hb
  let g := e.comp f
  have u := ha.lift f
  have i := ht.lift g
  refine (de g i u hb).and ((u.leS hb).and ((hb.leS (hk.lift g)).and
    ((hb.leS (u.add ((hk.lift g).msp i).succ)).and
      ((Law.definable (hz.lift g) (hm.lift g) (fun {_ _} h {_} hi => hitDef (J := fun y => J (r (s y))) (hz.lift g) (dj.lift g) u hb h hi)
        (fun {_ _} h {_ _} hj hc => dc (g.comp h) (i.lift h) hj hc)).and ?_))))
  refine (hz.lift g).sharpEx (F := fun y c =>
    C (r (s y)) (t (r (s y))) (m (r (s y))) c ∧ ¬R.le (R.add (a (s y)) c) (b y)) ?_
  intro Ξ v h c hc
  exact (dc (g.comp h) (i.lift h) (hm.lift (g.comp h)) hc).and
    (((u.lift h).add hc).leS (hb.lift h)).neg

/-- With any fixed sharp readers satisfying the local trace equations,
successor induction refutes injectivity. Empty intermediate intervals
need no special case until the final at-most-one count. -/
theorem Trace.impossible (H : R.Models 0) (hx : Γ.sat σ x)
    (hz : Num R Γ z) (hm : Num R Γ m) (hk : Num R Γ k)
    (dj : RuleDef R Γ J) (de : TDef R Γ E) (dc : TDef R Γ C)
    (dl : TDef R Γ L) (du : TDef R Γ U)
    (small : R.le (m x) (R.len (z x))) (few : ¬R.le (m x) (k x))
    (func : Interval R (J x) (m x) (k x))
    (tr : Trace R (z x) (J x) (m x) (k x) (E x) (C x) (L x) (U x)) :
    ¬Injective R (J x) (m x) := by
  let d := H.discrete
  let ell (y : Γ.X) := R.len (R.len (z y))
  have sk := d.trans ((d.total _ _).resolve_left few) small
  have mm := d.refl (m x)
  let I (y : Γ.X) (t : D) := R.le t (ell y) →
    Good R (z y) (m y) (k y) (J y) (E y) (C y) t
  have loop : ∀ t, I x t := by
    refine Sharp.induct H (F := I) hx ?_ ?_ ?_
    · apply ((Num.last R Γ).leS (hz.len.len.lift Γ.ext)).imp
      exact Good.definable (hz.lift Γ.ext) (hm.lift Γ.ext) (hk.lift Γ.ext)
        (dj.lift Γ.ext) (de.lift Γ.ext) (dc.lift Γ.ext) (Num.last R Γ)
    · intro _
      refine ⟨_,d.least _,_,sk,tr.start,d.least _,d.refl _,?_,
        makeLaw H (PrefixLaw.full H ?_) tr.initial,_,small,
        (tr.initial _ mm _).mp rfl,?_⟩
      · rw [H.toBasic.msp_zero,d.zero_add]
        exact (d.le_iff ..).mpr ⟨_,rfl⟩
      · intro i hi
        obtain ⟨y,lt,hj⟩ := func.total _ hi
        exact ⟨y,d.trans ((d.total _ _).resolve_right lt) sk,hj,d.least _,lt⟩
      · rwa [d.zero_add]
    · intro t ih le
      have lt : ¬R.le (ell x) t := fun h => d.succ_gt t (d.trans le h)
      obtain ⟨a,sa,b,sb,ep,ab,bk,width,law,c,sc,hc,crowded⟩ :=
        ih ((d.total _ _).resolve_right lt)
      obtain ⟨ad,db,wdl,wdu⟩ := halves H ab width
      have sd := d.trans db sb
      obtain ⟨left,right,select⟩ := tr.step lt ep ab bk
      obtain ⟨u,hu⟩ := left.total _ mm
      obtain ⟨v,hv⟩ := right.total _ mm
      let sel : Γ.push.X → D → D → Prop := fun y => clip R (z y.1) (C y.1 y.2)
      have tsel : RuleDef R Γ.push sel := by
        intro Δ r e i j hi hj
        let f := Γ.ext.comp e
        exact (hj.leS (hz.len.lift f)).and (dc f ((Num.last R Γ).lift e) hi hj)
      have sum := PrefixLaw.sum H (Ctx.assign hx t)
        (hz.lift Γ.ext) (hm.lift Γ.ext)
        (A := fun y : Γ.push.X => L y.1 y.2) (B := fun y : Γ.push.X => U y.1 y.2)
        (C := sel)
        (fun {_ _} e {_ _} hi hj => dl (Γ.ext.comp e) ((Num.last R Γ).lift e) hi hj)
        (fun {_ _} e {_ _} hi hj => du (Γ.ext.comp e) ((Num.last R Γ).lift e) hi hj)
        tsel small left right (readLaw H small law) (fun _ _ => cover H ad db)
        (fun _ i => disjoint H func db bk i) mm hu hv ⟨sc,hc⟩
      rcases select u hu with ⟨p,next,same⟩|⟨p,next,same⟩
      · exact ⟨_,sa,_,sd,next,ad,d.trans db bk,by rw [H.toBasic.msp_succ]; exact wdl,
          makeLaw H left same,_,d.trans (left.bound mm hu) small,(same _ mm _).mp hu,p⟩
      · refine ⟨_,sd,_,sb,next,db,bk,by rw [H.toBasic.msp_succ]; exact wdu,
          makeLaw H right same,_,d.trans (right.bound mm hv) small,(same _ mm _).mp hv,?_⟩
        intro bad
        apply crowded
        rw [sum,← d.add_assoc]
        exact d.trans ((d.add_le ..).mp p) bad
  intro inj
  obtain ⟨a,_,b,_,_,ab,_,width,law,c,sc,hc,crowded⟩ :=
    loop (ell x) (d.refl _)
  have top : R.msp (k x) (ell x) = R.zero := (msp_cut H).mpr (H.len_mono sk)
  rw [top,d.succ_zero] at width
  have singleton {i : D} (h : hit R (z x) (J x) a b i) :
      J x i a ∧ R.le (R.add a R.one) b := by
    obtain ⟨y,_,j,lo,hi⟩ := h
    have up : R.le y a :=
      (d.add_le _ _ R.one).mpr (d.trans (d.discrete hi) width)
    rw [d.antisymm up lo] at j hi
    exact ⟨j,d.discrete hi⟩
  let V := Γ.push.push.push
  let e := (Γ.ext.comp Γ.push.ext).comp Γ.push.push.ext
  have i := (Num.last R Γ).lift (Γ.push.ext.comp Γ.push.push.ext)
  have u := (Num.last R Γ.push).lift Γ.push.push.ext
  have v := Num.last R Γ.push.push
  let F : V.X → D → Prop := fun y => hit R (z (y.1.1.1)) (J y.1.1.1) y.1.2 y.2
  let sel : V.X → D → D → Prop := fun y => clip R (z y.1.1.1) (C y.1.1.1 y.1.1.2)
  have fs : TestDef R V F := fun {_ _} r {_} h =>
    hitDef (J := fun y : V.X => J y.1.1.1) (hz.lift e) (dj.lift e) u v r h
  have cs : RuleDef R V sel := fun {_ _} r {_ _} p q =>
    (q.leS (hz.len.lift (e.comp r))).and (dc (e.comp r) (i.lift r) p q)
  have here := Ctx.assign (Ctx.assign (Ctx.assign hx (ell x)) a) b
  rcases PrefixLaw.one H (Γ := V) (C := sel) (F := F) here (hz.lift e) (hm.lift e)
    cs fs small (readLaw H small law)
    (fun i j li lj p q => inj i j a li lj (singleton p).1 (singleton q).1)
    mm ⟨sc,hc⟩ with h|⟨h,j,_,p⟩
  · apply crowded
    rw [h,d.add_zero]
    exact ab
  · rw [h] at crowded
    exact crowded (singleton p).2

end SIT.Sharp.Split
