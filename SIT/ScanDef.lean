import SIT.ScanPairs
import SIT.UniformPatterns

/-! Uniform bounded formulas for the pair transducer. Each quantifier over a
prefix or a cut is bounded by the scale of the word being inspected. -/
namespace SIT.UniformB
open Param (Ctx Proj Ext WFun Model Rel)
open Scan

def TestDef (H : Scan.Test) :=
  ∀ {Γ : Ctx} {a : WFun Γ}, Constants Γ → WNum Γ a → Pred Γ (fun m i => H m (a m i))

theorem highDef : TestDef Scan.high :=
  fun k ha => k.two.le ha.raw

variable {Γ : Ctx} {x y p d a b : WFun Γ} {H : Scan.Test}

theorem WNum.carry (hp : WNum Γ p) (k : Constants Γ) :
    Pred Γ (fun m i => Scan.carry (p m i)) := by
  unfold Scan.carry
  apply hp.cut k
  intro Δ ρ e u v _ hv
  refine (hv.oneDigit (k.lift e)).and ?_
  exact (hv.raw.eq (k.one.lift e)).or ((k.one.lift e).add (k.two.lift e) hv.raw)

theorem WNum.allCut (hx : WNum Γ x) (k : Constants Γ)
    {P : ∀ m, Γ.X m → m.R.Word → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u v : WFun Δ}, WNum Δ u → WNum Δ v →
        Pred Δ (fun m i => P m (ρ m i) (u m i) (v m i))) :
    Pred Γ (fun m i => ∀ u v, x m i = u ⋄ v → P m i u v) :=
  (hx.cut k (P := fun m i u v => ¬P m i u v)
    (by intro Δ ρ e u v hu hv; exact (hp e hu hv).neg)).neg.congr
      (by intro m i; simp [Scan.join])

theorem WNum.allPref (hx : WNum Γ x) (k : Constants Γ)
    {P : ∀ m, Γ.X m → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ →
      ∀ {u : WFun Δ}, WNum Δ u → Pred Δ (fun m i => P m (ρ m i) (u m i))) :
    Pred Γ (fun m i => ∀ u, Pref u (x m i) → P m i u) := by
  refine (hx.allCut k (P := fun m i u _ => P m i u)
    (by intro Δ ρ e u v hu _; exact hp e hu)).congr ?_
  intro m i
  constructor
  · rintro h u ⟨v,e⟩; exact h u v e
  · exact fun h u v e => h u ⟨v,e⟩

theorem Pred.onBit {p : Rel Γ} (hp : Pred Γ p) {P : ∀ m, Γ.X m → Nat → Prop}
    (hP : ∀ i, Pred Γ (fun m x => P m x i)) :
    Pred Γ (fun m x => P m x (bit (p m x))) := by
  refine ((hp.and (hP 1)).or (hp.neg.and (hP 0))).congr ?_
  intro m i
  by_cases h : p m i <;> simp [bit,h]

theorem WNum.emit (hd : WNum Γ d) (hp : WNum Γ p) (ha : WNum Γ a) (hb : WNum Γ b)
    (k : Constants Γ) (hH : TestDef H) :
    Pred Γ (fun m i => d m i = Scan.emit H (p m i) (a m i) (b m i)) := by
  unfold Scan.emit
  apply (hp.carry k).onBit (P := fun m i u =>
    d m i = output m (u + bit (H m (a m i)) + bit (H m (b m i))))
  intro u
  apply (hH k ha).onBit (P := fun m i v => d m i = output m (u + v + bit (H m (b m i))))
  intro v
  apply (hH k hb).onBit (P := fun m i w => d m i = output m (u + v + w))
  intro w
  let t : Words.Tok := match u + v + w with | 0 => .tick | 1 => .v | 2 => .eq | _ => .zero
  refine Pred.congr ((WordGraph.token k t).test (Δ := Γ) (r := fun _ i => i)
    ⟨fun _ h => h,fun h => h⟩ hd) ?_
  exact fun _ _ => eq_comm

theorem WNum.even (hx : WNum Γ x) (hy : WNum Γ y) (k : Constants Γ) (hH : TestDef H) :
    Pred Γ (fun m i => Scan.Even H (x m i) (y m i)) := by
  unfold Scan.Even
  refine (hy.scale.mul hy.scale hx.scale).and ?_
  apply hy.allPref k
  intro Δ ρ e q hq
  apply hq.allCut (k.lift e)
  intro Θ σ f p d hp hd
  have ke := k.lift (e.comp f)
  apply (hd.oneDigit ke).imp
  apply (hx.lift (e.comp f)).allPref ke
  intro Λ τ g z hz
  have sq := hq.scale.lift (f.comp g)
  apply (sq.mul sq hz.scale).imp
  apply hz.allCut (ke.lift g)
  intro Ω μ j u b hu hb
  have kj := ke.lift (g.comp j)
  apply (hb.oneDigit kj).imp
  apply hu.allCut kj
  intro Ξ π l t a _ ha
  have kl := kj.lift l
  apply (ha.oneDigit kl).imp
  have s := (g.comp j).comp l
  exact (hd.lift s).emit (hp.lift s) ha (hb.lift l) kl hH

end SIT.UniformB
