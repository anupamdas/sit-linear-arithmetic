import SIT.SharpRound

/-! # Sharp formulas for all reads and writes of a crowded-half round -/
namespace SIT.Sharp.Split.Plan
open FragBuss FragDef
variable {D : Type} {R : Ops D} {Γ : Ctx D} {P : Γ.X → Plan R}
    {w t a b i c j d : Fn Γ}

theorem middleDef (ha : Num R Γ a) (hb : Num R Γ b) :
    Num R Γ (fun x => middle R (a x) (b x)) := (ha.add hb).half

theorem xloDef (ha : Num R Γ a) (hb : Num R Γ b) (right : Bool) :
    Num R Γ (fun x => xlo R right (a x) (b x)) := by
  cases right
  · exact ha
  · exact middleDef ha hb

theorem xhiDef (ha : Num R Γ a) (hb : Num R Γ b) (right : Bool) :
    Num R Γ (fun x => xhi R right (a x) (b x)) := by
  cases right
  · exact middleDef ha hb
  · exact hb

variable (p : Def R Γ P)
include p

theorem Def.ell : Num R Γ (fun x => (P x).ell) := p.z.len.len

theorem Def.loc : Num R Γ (fun x => (P x).loc) := (p.J.add p.J).succ

theorem Def.width : Num R Γ (fun x => (P x).width) := p.loc.succ.succ

theorem Def.base (ht : Num R Γ t) : Num R Γ (fun x => (P x).base (t x)) := ht.mul p.width

theorem Def.off (right : Bool) : Num R Γ (fun x => (P x).off right) := by
  cases right
  · exact Num.zero R Γ
  · exact p.J

theorem Def.tape (hw : Num R Γ w) (hi : Num R Γ i) (hc : Num R Γ c) :
    Pred R Γ (fun x => (P x).tape (w x) (i x) (c x)) :=
  Row.definable p.pad (p.ell.mul p.width) hw hi hc

theorem Def.line (hw : Num R Γ w) (ht : Num R Γ t) (right : Bool) :
    RuleDef R Γ (fun x => (P x).line right (w x) (t x)) := by
  intro Δ s e i c hi hc
  let q := p.lift e
  have iz := hi.eqS (Num.zero R Δ)
  exact (iz.and (hc.eqS (Num.zero R Δ))).or (iz.neg.and ((hi.leS q.J).and
    (q.tape (hw.lift e) (((p.base ht).lift e).add ((q.off right).add hi)) hc)))

theorem Def.endsAt (hw : Num R Γ w) (ht : Num R Γ t) (ha : Num R Γ a) (hb : Num R Γ b) :
    Pred R Γ (fun x => (P x).ends (w x) (t x) (a x) (b x)) := by
  unfold ends
  refine ((ht.eqS (Num.zero R Γ)).and ((ha.eqS (Num.zero R Γ)).and (hb.eqS p.k))).or ?_
  apply p.z.sharpEx
  intro Δ s e i hi
  let q := p.lift e
  exact (hi.succ.eqS (ht.lift e)).and
    ((q.tape (hw.lift e) ((q.base hi).add q.loc).succ (ha.lift e)).and
      (q.tape (hw.lift e) ((q.base hi).add q.loc.succ).succ (hb.lift e)))

theorem Def.ends (hw : Num R Γ w) :
    TransDef R Γ (fun x => (P x).ends (w x)) :=
  fun {_ _} e {_ _ _} => (p.lift e).endsAt (hw.lift e)

theorem Def.predicate (ha : Num R Γ a) (hb : Num R Γ b) (right : Bool) :
    TestDef R Γ (fun x => (P x).predicate right (a x) (b x)) :=
  hitDef (J := fun x => (P x).map) p.z p.map (xloDef ha hb right) (xhiDef ha hb right)

theorem Def.part (ha : Num R Γ a) (hb : Num R Γ b) (right : Bool) :
    TransDef R Γ (fun x => (P x).part right (a x) (b x)) :=
  Blocks.Part.defn (P := fun x => (P x).predicate right (a x) (b x))
    p.z p.b p.r (p.predicate ha hb right)

theorem Def.load (hw : Num R Γ w) (ht : Num R Γ t) (ha : Num R Γ a)
    (hb : Num R Γ b) (right : Bool) :
    RuleDef R Γ (fun x => (P x).load right (w x) (t x) (a x) (b x)) :=
  Blocks.Read.defn (F := fun x => (P x).part right (a x) (b x))
    (V := fun x => (P x).line right (w x) (t x))
    p.z p.b (p.part ha hb right) (p.line hw ht right)

private theorem Def.loadAt (hw : Num R Γ w) (ht : Num R Γ t) (ha : Num R Γ a)
    (hb : Num R Γ b) (hi : Num R Γ i) (hc : Num R Γ c) (right : Bool) :
    Pred R Γ (fun x => (P x).load right (w x) (t x) (a x) (b x) (i x) (c x)) :=
  p.load hw ht ha hb right (s := id) ⟨Nat.le_refl _,fun h => h⟩ hi hc

theorem Def.counts (hw : Num R Γ w) (right : Bool) :
    TransDef R Γ (fun x => (P x).counts right (w x)) := by
  intro Δ s e t i c ht hi hc
  unfold Plan.counts
  apply (p.z.lift e).sharpEx
  intro Θ u f a ha
  apply (p.z.lift (e.comp f)).sharpEx
  intro Ψ v g b hb
  let l := f.comp g
  let q := p.lift (e.comp l)
  have w' := hw.lift (e.comp l)
  exact (q.endsAt w' (ht.lift l) (ha.lift g) hb).and
    (q.loadAt w' (ht.lift l) (ha.lift g) hb (hi.lift l) (hc.lift l) right)

theorem Def.left (hw : Num R Γ w) (ht : Num R Γ t) (ha : Num R Γ a) (hb : Num R Γ b) :
    Pred R Γ (fun x => (P x).left (w x) (t x) (a x) (b x)) := by
  unfold Plan.left
  apply p.z.sharpEx
  intro Δ s e c hc
  exact (p.load hw ht ha hb false e (p.m.lift e) hc).and
    ((((ha.lift e).add hc).leS ((middleDef ha hb).lift e)).neg)

theorem Def.current (hw : Num R Γ w) :
    TransDef R Γ (fun x => (P x).current (w x)) := by
  intro Δ s e t i c ht hi hc
  unfold Plan.current
  refine ((ht.eqS (Num.zero R Δ)).and (hc.eqS hi)).or ?_
  apply (p.z.lift e).sharpEx
  intro Θ u f k hk
  apply (hk.succ.eqS (ht.lift f)).and
  apply (p.z.lift (e.comp f)).sharpEx
  intro Ψ v g a ha
  apply (p.z.lift ((e.comp f).comp g)).sharpEx
  intro Ω r h b hb
  let l := g.comp h
  let m := f.comp l
  let q := p.lift (e.comp m)
  have w' := hw.lift (e.comp m)
  have test := q.left w' (hk.lift l) (ha.lift h) hb
  exact (q.endsAt w' (hk.lift l) (ha.lift h) hb).and
    ((test.and (q.loadAt w' (hk.lift l) (ha.lift h) hb (hi.lift m) (hc.lift m) false)).or
      (test.neg.and (q.loadAt w' (hk.lift l) (ha.lift h) hb (hi.lift m) (hc.lift m) true)))

theorem Def.write (hw : Num R Γ w) (ht : Num R Γ t) (hj : Num R Γ j)
    (ha : Num R Γ a) (hb : Num R Γ b) (hd : Num R Γ d) (right : Bool) :
    Pred R Γ (fun x => (P x).write right (w x) (t x) (j x) (a x) (b x) (d x)) := by
  unfold Plan.write
  apply p.z.sharpEx
  intro Δ s e i hi
  apply ((p.J.lift e).leS hi).neg.and
  apply ((hj.lift e).eqS (((p.off right).lift e).add hi)).and
  apply (p.z.lift e).sharpEx
  intro Θ r f c hc
  let g := e.comp f
  apply (p.line hw ht right g (hi.lift f) hc).and
  exact Blocks.Next.defn (F := fun x => (P x).part right (a x) (b x))
    p.z p.b (p.part ha hb right) g (hi.lift f) hc (hd.lift g)

theorem Def.adjust (hw : Num R Γ w) (ht : Num R Γ t) (hj : Num R Γ j)
    (ha : Num R Γ a) (hb : Num R Γ b) (hd : Num R Γ d) :
    Pred R Γ (fun x => (P x).adjust (w x) (t x) (j x) (a x) (b x) (d x)) := by
  have test := p.left hw ht ha hb
  have mid := hd.eqS (middleDef ha hb)
  exact ((hj.eqS p.loc).and ((test.and (hd.eqS ha)).or (test.neg.and mid))).or
    ((hj.eqS p.loc.succ).and ((test.and mid).or (test.neg.and (hd.eqS hb))))

theorem Def.action : QuadDef R Γ (fun x => (P x).action) := by
  intro Δ s e t j w d ht hj hw hd
  unfold Plan.action
  apply (p.z.lift e).sharpEx
  intro Θ u f a ha
  apply (p.z.lift (e.comp f)).sharpEx
  intro Ψ v g b hb
  let l := f.comp g
  let q := p.lift (e.comp l)
  have w' := hw.lift l
  have t' := ht.lift l
  have j' := hj.lift l
  have d' := hd.lift l
  have a' := ha.lift g
  exact (q.endsAt w' t' a' hb).and
    ((q.write w' t' j' a' hb d' false).or ((q.write w' t' j' a' hb d' true).or
      (q.adjust w' t' j' a' hb d')))

end SIT.Sharp.Split.Plan
