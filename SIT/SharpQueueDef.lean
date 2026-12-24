import SIT.SharpQueue

/-!
# Sharp predicates for the sorted queue

At any step the input keys K, their letters L, and the earlier tape W
are sharp readers. Only positions and letters bounded by |z| are bound
in the following tests. In particular no key word is quantified.
-/
namespace SIT.Sharp.Queue
open FragBuss FragDef
variable {D : Type} {R : Ops D} {Γ : Ctx D}
    {z sep s p q i a k d y : Fn Γ}
    {K W : Γ.X → Test D} {L : Γ.X → Letters D}
    (hz : Num R Γ z) (hsep : Num R Γ sep) (hK : RuleDef R Γ K)
    (hL : TransDef R Γ L) (hW : RuleDef R Γ W)

private theorem here (Γ : Ctx D) : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩

include hz hsep hW in
theorem Start.defn (hs : Num R Γ s) (hp : Num R Γ p) :
    Pred R Γ (fun v => Start R (z v) (sep v) (W v) (s v) (p v)) := by
  unfold Start
  apply (hp.leS hs).and
  apply Pred.and
  · apply (hp.eqS (Num.zero R Γ)).or
    apply hz.sharpEx
    intro Δ r e q hq
    exact (hq.succ.eqS (hp.lift e)).and (hW e hq (hsep.lift e))
  · apply hz.sharpAll
    intro Δ r e q hq
    exact ((hp.lift e).leS hq).imp (((hs.lift e).leS hq).neg.imp (hW e hq (hsep.lift e)).neg)

include hz hL hW in
theorem Copy.defn (hi : Num R Γ i) (hp : Num R Γ p) (hk : Num R Γ k) :
    Pred R Γ (fun v => Copy R (z v) (L v) (W v) (i v) (p v) (k v)) := by
  unfold Copy
  apply hz.sharpAll
  intro Δ r e j hj
  apply ((hk.lift e).leS hj).neg.imp
  apply (hz.lift e).sharpEx
  intro Θ t f d hd
  let g := e.comp f
  exact (hL g (hi.lift g) (hj.lift f) hd).and (hW g ((hp.lift g).add (hj.lift f)) hd)

include hz hsep hL hW in
theorem Record.defn (hi : Num R Γ i) (ha : Num R Γ a) (hp : Num R Γ p) (hq : Num R Γ q) :
    Pred R Γ (fun v => Record R (z v) (sep v) (L v) (W v) (i v) (a v) (p v) (q v)) :=
  (Start.defn hz hsep hW hq hp).and ((hW (here Γ) hq hsep).and
    (((hp.add ha).eqS hq).and (Copy.defn hz hL hW hi hp ha)))

include hz hsep hL hW in
theorem Done.defn (hs : Num R Γ s) (hi : Num R Γ i) (ha : Num R Γ a) :
    Pred R Γ (fun v => Done R (z v) (sep v) (L v) (W v) (s v) (i v) (a v)) := by
  unfold Done
  apply hz.sharpEx
  intro Δ r e p hp
  apply (hz.lift e).sharpEx
  intro Θ t f q hq
  let g := e.comp f
  exact ((hs.lift g).leS hq).neg.and
    (Record.defn (hz.lift g) (hsep.lift g) (hL.lift g) (hW.lift g)
      (hi.lift g) (ha.lift g) (hp.lift f) hq)

include hz hsep hK hL hW in
theorem Pending.defn (hs : Num R Γ s) (hi : Num R Γ i) (ha : Num R Γ a) :
    Pred R Γ (fun v => Pending R (z v) (sep v) (K v) (L v) (W v) (s v) (i v) (a v)) :=
  (hK (here Γ) hi ha).and (Done.defn hz hsep hL hW hs hi ha).neg

include hz hsep hK hL hW in
theorem First.defn (hs : Num R Γ s) (hi : Num R Γ i) (ha : Num R Γ a) :
    Pred R Γ (fun v => First R (z v) (sep v) (K v) (L v) (W v) (s v) (i v) (a v)) := by
  unfold First
  apply (Pending.defn hz hsep hK hL hW hs hi ha).and
  apply hz.sharpAll
  intro Δ r e j hj
  apply (hz.lift e).sharpAll
  intro Θ t f b hb
  let g := e.comp f
  exact (Pending.defn (hz.lift g) (hsep.lift g) (hK.lift g) (hL.lift g) (hW.lift g)
    (hs.lift g) (hj.lift f) hb).imp (((ha.lift g).leS hb).and
      ((hb.eqS (ha.lift g)).imp ((hi.lift g).leS (hj.lift f))))

include hz hsep hW in
theorem Cursor.defn (hs : Num R Γ s) (hp : Num R Γ p) (hk : Num R Γ k) :
    Pred R Γ (fun v => Cursor R (z v) (sep v) (W v) (s v) (p v) (k v)) :=
  (Start.defn hz hsep hW hs hp).and ((hp.add hk).eqS hs)

include hz hsep hK hL hW in
theorem Progress.defn (hs : Num R Γ s) :
    Pred R Γ (fun v => Progress R (z v) (sep v) (K v) (L v) (W v) (s v)) := by
  unfold Progress
  apply hz.sharpAll
  intro Δ r e i hi
  apply (hz.lift e).sharpAll
  intro Θ t f a ha
  let g := e.comp f
  apply (First.defn (hz.lift g) (hsep.lift g) (hK.lift g) (hL.lift g) (hW.lift g)
    (hs.lift g) (hi.lift f) ha).imp
  apply (hz.lift g).sharpEx
  intro Ξ u h p hp
  apply (hz.lift (g.comp h)).sharpEx
  intro Ω v l k hk
  let j := h.comp l
  let m := g.comp j
  exact (Cursor.defn (hz.lift m) (hsep.lift m) (hW.lift m) (hs.lift m) (hp.lift l) hk).and
    ((hk.leS (ha.lift j)).and (Copy.defn (hz.lift m) (hL.lift m) (hW.lift m)
      (hi.lift (f.comp j)) (hp.lift l) hk))

include hz hsep hK hL hW in
theorem Visit.defn (hs : Num R Γ s) (hi : Num R Γ i) (ha : Num R Γ a) (hk : Num R Γ k) :
    Pred R Γ (fun v => Visit R (z v) (sep v) (K v) (L v) (W v) (s v) (i v) (a v) (k v)) := by
  unfold Visit
  apply (First.defn hz hsep hK hL hW hs hi ha).and
  apply hz.sharpEx
  intro Δ r e p hp
  exact Cursor.defn (hz.lift e) (hsep.lift e) (hW.lift e) (hs.lift e) hp (hk.lift e)

include hz hsep hK hL hW in
theorem Issue.defn (hs : Num R Γ s) (hd : Num R Γ d) :
    Pred R Γ (fun v => Issue R (z v) (sep v) (K v) (L v) (W v) (s v) (d v)) := by
  unfold Issue
  apply hz.sharpEx
  intro Δ r e i hi
  apply (hz.lift e).sharpEx
  intro Θ t f a ha
  apply (hz.lift (e.comp f)).sharpEx
  intro Ξ u h k hk
  let g := (e.comp f).comp h
  have v := hi.lift (f.comp h)
  have b := ha.lift h
  exact (Visit.defn (hz.lift g) (hsep.lift g) (hK.lift g) (hL.lift g) (hW.lift g)
    (hs.lift g) v b hk).and (((hk.eqS b).and ((hd.lift g).eqS (hsep.lift g))).or
      ((b.leS hk).neg.and (hL g v hk (hd.lift g))))

include hz hsep hK hL hW in
theorem Charge.defn (hs : Num R Γ s) (hy : Num R Γ y) :
    Pred R Γ (fun v => Charge R (z v) (sep v) (K v) (L v) (W v) (s v) (y v)) := by
  unfold Charge
  apply hz.sharpEx
  intro Δ r e i hi
  apply (hz.lift e).sharpEx
  intro Θ t f a ha
  apply (hz.lift (e.comp f)).sharpEx
  intro Ξ u h k hk
  let g := (e.comp f).comp h
  have v := hi.lift (f.comp h)
  have b := ha.lift h
  exact (Visit.defn (hz.lift g) (hsep.lift g) (hK.lift g) (hL.lift g) (hW.lift g)
    (hs.lift g) v b hk).and ((hk.leS b).and ((v.add hk).eqS (hy.lift g)))

end SIT.Sharp.Queue
