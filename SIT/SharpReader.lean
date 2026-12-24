import SIT.SharpLocal
import SIT.SharpGlobal
import SIT.SharpFields
import SIT.SharpLocalExist

/-! # Sharp reader and polynomial capacity of the global table -/
namespace SIT.Sharp.Blocks
open FragBuss Semantics FragDef FragModal
variable {D : Type} {R : Ops D} {Γ : Ctx D} {x : Γ.X} {σ : Val D}
  {F : Γ.X → D → D → D → Prop} {P : Γ.X → D → Prop} {z b r t : Fn Γ}

def Part (R : Ops D) (z b r : D) (P : D → Prop) (a s c : D) : Prop :=
  LocalCount.Count R z b r (fun i => P i ∧ ¬R.le s i) a c

theorem Part.defn (hz : Num R Γ z) (hb : Num R Γ b) (hr : Num R Γ r)
    (hp : TestDef R Γ P) :
    TransDef R Γ (fun x => Part R (z x) (b x) (r x) (P x)) := by
  intro Δ s e a i c ha hi hc
  apply LocalCount.Count.defn (P := fun y j => P (s y) j ∧ ¬R.le (i y) j)
    (hz.lift e) (hb.lift e) (hr.lift e) _ ha hc
  intro Θ q f j hj
  exact (hp (e.comp f) hj).and ((hi.lift f).leS hj).neg

theorem Next.defn (hz : Num R Γ z) (hb : Num R Γ b) (hd : TransDef R Γ F) :
    TransDef R Γ (fun x => Next R (z x) (b x) (F x)) := by
  intro Δ s e j u v hj hu hv
  unfold Next
  apply (hz.lift e).sharpEx
  intro Θ q f d hd'
  exact (hd (e.comp f) ((hj.lift f).mul (hb.lift (e.comp f)))
    ((hj.succ.lift f).mul (hb.lift (e.comp f))) hd').and
    (((hu.lift f).add hd').eqS (hv.lift f))

def Reader (R : Ops D) (z b r t w : D) (P : D → Prop) :=
  Read R z b (Part R z b r P) (Row R z t w)

theorem Reader.defn {w : Fn Γ} (hz : Num R Γ z) (hb : Num R Γ b) (hr : Num R Γ r)
    (ht : Num R Γ t) (hw : Num R Γ w) (hp : TestDef R Γ P) :
    RuleDef R Γ (fun y => Reader R (z y) (b y) (r y) (t y) (w y) (P y)) :=
  Read.defn (F := fun y => Part R (z y) (b y) (r y) (P y))
    (V := fun y => Row R (z y) (t y) (w y)) hz hb (Part.defn hz hb hr hp)
    fun {_ _} e {_ _} => Row.definable (hz.lift e) (ht.lift e) (hw.lift e)

theorem Part.total (H : R.Models 0) (hz : Num R Γ z) (hb : Num R Γ b) (hr : Num R Γ r)
    (hp : TestDef R Γ P) (hs : Γ.sat σ x)
    (g : Budget.Block H (R.len (z x)) (b x) (r x)) (a s : D) :
    ∃ c, Part R (z x) (b x) (r x) (P x) a s c := by
  apply LocalCount.Count.exists_count (Γ := Γ.push) (P := fun y i => P y.1 i ∧ ¬ R.le y.2 i)
    H (hz.lift Γ.ext) (hb.lift Γ.ext) (hr.lift Γ.ext) _ (Ctx.assign hs s) g
  intro Δ q e i hi
  exact (hp (Γ.ext.comp e) hi).and (((Num.last R Γ).lift e).leS hi).neg

noncomputable def limit (H : R.Models 0) (z : D) :=
  power H.ring (H.ring.addFn z (H.ring.emb 2)) (2*(289*289))

theorem fit (H : R.Models 0) {z b t r : D}
    (g : Budget.Block H (R.len z) b r) (ht : R.le (R.mul t b) (R.len z)) :
    R.le (R.mul t (R.len (R.len z))) (R.mul (H.ring.emb (289*289)) (R.len z)) := by
  have he : R.len z ≠ R.zero := fun e =>
    H.discrete.succ_gt R.zero (by rw [H.discrete.succ_zero,← e]; exact H.discrete.trans g.pos g.fits)
  have h := mul_l H (R.mul t (R.len (R.len z)))
    (H.discrete.one_le (mt (len_zero_iff H (R.len z)).mp he))
  rw [H.discrete.mul_one] at h
  exact H.discrete.trans h (g.compress ht)

theorem build (H : R.Models 0) (hx : Γ.sat σ x) (hz : Num R Γ z) (hb : Num R Γ b)
    (ht : Num R Γ t) (hd : TransDef R Γ F) {r : D}
    (g : Budget.Block H (R.len (z x)) (b x) r) (u : R.le (R.mul (t x) (b x)) (R.len (z x)))
    {Q : D → Prop} (h : Local R Q (b x) (F x)) :
    ∃ w, R.le w (limit H (z x)) ∧ Table R (z x) (t x) (b x) (F x) (Row R (z x) (t x) w) := by
  have d : InvDef R Γ (fun y j c => R.le c (R.mul j (b y))) :=
    fun {_ _} e {_ _} hj hc => hc.leS (hj.mul (hb.lift e))
  have small := fit H g u
  have cap := H.discrete.trans (H.discrete.trans small (le_add H _ R.one))
    (capacity H (z x) (289*289))
  obtain ⟨w,hw,all,step⟩ := accumulate (Inv := fun y j c => R.le c (R.mul j (b y))) (T := fun y => Next R (z y) (b y) (F y)) H hx hz ht (Next.defn hz hb hd) d
    (div_bound H g.pos u) cap (H.discrete.least _)
    (fun j c lt hj _ => advance H h g.fits u j c lt hj)
  refine ⟨w,polynomial H _ _ (H.discrete.trans hw small),?_,Row.unique H,
    Row.zero ..,?_,fun {_ _ _} => step _ _ _⟩
  · exact fun j hj => (all j hj).imp fun _ a => a.1
  · intro j c hj hc
    obtain ⟨v,hv,h⟩ := all j hj
    exact (Row.unique H hv hc) ▸ h

theorem Part.law (H : R.Models 0) (hz : Num R Γ z) (hb : Num R Γ b) (hr : Num R Γ r)
    (hp : TestDef R Γ P) (hs : Γ.sat σ x)
    (g : Budget.Block H (R.len (z x)) (b x) (r x)) :
    Local R (P x) (b x) (Part R (z x) (b x) (r x) (P x)) :=
  ⟨Part.total H hz hb hr hp hs g,LocalCount.Count.unique H g,fun {_ _ _} h => h.1,
   LocalCount.Count.prefix_le H g,LocalCount.Count.prefix_zero H g,LocalCount.Count.prefix_step H g⟩

end SIT.Sharp.Blocks
