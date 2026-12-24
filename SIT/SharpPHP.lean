import SIT.SharpExecute
import SIT.SharpPad

/-!
# Pigeonhole principle for sharp maps on length-bounded intervals

The only induction assumption throughout is rank-zero successor induction
in the functional language with MSP. The graph may have arbitrary fixed
parameters. Its domain and codomain bounds are model elements.
-/
namespace SIT.Sharp
open FragBuss FragDef Semantics Split
variable {D : Type} {R : Ops D} {Γ : Ctx D} {σ : Val D} {x : Γ.X}
    {J : Γ.X → D → D → Prop} {z m k : D}

theorem php (H : R.Models 0) (hx : Γ.sat σ x) (dj : RuleDef R Γ J)
    {z m k : D} (small : R.le m (R.len z)) (few : ¬R.le m k)
    (func : Interval R (J x) m k) : ¬Injective R (J x) m := by
  let d := H.discrete
  have pos : R.len z ≠ R.zero := fun e =>
    few (d.trans small (by rw [e]; exact d.least _))
  have ks := d.trans ((d.total ..).resolve_left few) small
  obtain ⟨b,r,block⟩ := Budget.exists_block H _ pos
  obtain ⟨j,lo,hi⟩ := div_exists H block.pos small
  have jb := d.trans lo small
  obtain ⟨pad,a,hpad,ht,hr,max,cap⟩ := Budget.Block.pad H block jb
  let Δ := Γ.push.push.push.push.push.push.push
  let v : Δ.X := (((((((x,z),m),k),b),r),j),pad)
  let P : Δ.X → Plan R := fun y =>
    ⟨y.1.1.1.1.1.1.2,y.2,y.1.1.1.1.1.2,y.1.1.1.1.2,y.1.1.1.2,y.1.1.2,y.1.2,
      J y.1.1.1.1.1.1.1⟩
  have hv := Ctx.assign (Ctx.assign (Ctx.assign (Ctx.assign
    (Ctx.assign (Ctx.assign (Ctx.assign hx z) m) k) b) r) j) pad
  let e1 := Γ.push.push.push.push.push.push.ext
  let e2 := Γ.push.push.push.push.push.ext.comp e1
  let e3 := Γ.push.push.push.push.ext.comp e2
  let e4 := Γ.push.push.push.ext.comp e3
  let e5 := Γ.push.push.ext.comp e4
  let e6 := Γ.push.ext.comp e5
  have hd : Plan.Def R Δ P := ⟨(Num.last R Γ).lift e6,
    Num.last R Γ.push.push.push.push.push.push,(Num.last R Γ.push).lift e5,
    (Num.last R Γ.push.push).lift e4,(Num.last R Γ.push.push.push).lift e3,
    (Num.last R Γ.push.push.push.push).lift e2,(Num.last R Γ.push.push.push.push.push).lift e1,
    fun {_ _} e {_ _} => dj ((Γ.ext.comp e6).comp e)⟩
  have fit : Plan.Fits H (P v) := ⟨hpad,small,ks,block,jb,hi⟩
  obtain ⟨w,fill⟩ := nestedFill H (Γ := Δ) (x := v) (T := fun y => (P y).action)
    hv hd.pad hd.ell hd.width hd.action ht hr max cap (d.succ_ne_zero _) (Plan.prior H (P v))
  exact Plan.refute H (x := v) hv hd fit (w := w) fill few func

theorem php_le (H : R.Models 0) (hx : Γ.sat σ x) (dj : RuleDef R Γ J)
    (small : R.le m (R.len z)) (func : Interval R (J x) m k) (inj : Injective R (J x) m) :
    R.le m k :=
  Classical.byContradiction (fun few => php H hx dj small few func inj)

end SIT.Sharp
