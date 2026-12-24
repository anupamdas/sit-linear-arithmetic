import SIT.FragCountRows
import SIT.FragModalReplayDef
import SIT.FragLengthSquare

/-!
# Positive formulas for packed tables

The contents of every relevant slot are checked by a sharp universal
scan. Each step may have its own bounded existential witnesses.
-/
namespace SIT.FragDef
open FragBuss FragCount Semantics
variable {D : Type} {R : Ops D} {i : Nat} {Γ Δ : Ctx D}
    {r : Δ.X → Γ.X} {C n t k a b : Fn Γ}

theorem Num.twice (ht : Num R Γ t) : Num R Γ (fun x => FragCount.cap R (t x)) :=
  (ht.add ht).succ

theorem Num.slot (hn : Num R Γ n) (hk : Num R Γ k) (H : R.Models i) :
    Num R Γ (fun x => FragCount.slot H (n x) (k x)) := hk.rmul H hn.len

theorem Num.fetch (ht : Num R Γ t) (hC : Num R Γ C) (hn : Num R Γ n)
    (hk : Num R Γ k) (ha : Num R Γ a) (H : R.Models i) :
    Sig R Γ (fun x => Fetch H (C x) (n x) (t x) (k x) (a x)) := by
  refine Sig.congr (P := fun x =>
    ∃ p, R.le p (FragCount.cap R (n x)) ∧ H.lenOps.Jump (R.len (n x)) p ∧
    ∃ z, R.le z (FragCount.cap R (C x)) ∧ H.lenOps.Jump (FragCount.slot H (n x) (k x)) z ∧
    ∃ q, R.le q (t x) ∧ ∃ r, R.le r (t x) ∧
      H.ring.addFn (H.ring.mulFn (H.ring.addFn (H.ring.mulFn q p) (a x)) z) r = t x ∧
      H.ring.LT r z ∧ H.ring.LT (a x) p) ?_ ?_
  · apply hn.twice.bind
    intro Δ r e p hp
    apply ((hn.len.lift e).jump hp H).yes.and
    apply (hC.twice.lift e).bind
    intro Θ s f z hz
    apply (((hn.slot hk H).lift (e.comp f)).jump hz H).yes.and
    apply (ht.lift (e.comp f)).bind
    intro Λ u g q hq
    apply (ht.lift ((e.comp f).comp g)).bind
    intro Ω v w d hd
    have ed := (e.comp f).comp (g.comp w)
    have pp := hp.lift (f.comp (g.comp w))
    have zz := hz.lift (g.comp w)
    have qa := ((hq.lift w).rmul H pp).radd H (ha.lift ed)
    exact ((((qa.rmul H zz).radd H hd).eq (ht.lift ed)).and
      ((hd.lt H zz).and ((ha.lift ed).lt H pp))).yes
  intro x
  constructor
  · rintro ⟨p,_,hp,z,l,hz,q,_,r,_,g⟩
    exact ⟨p,hp,z,l,hz,q,r,g⟩
  · rintro ⟨p,hp,z,l,hz,q,r,e,g⟩
    obtain ⟨_,lp,hp',_⟩ := H.bit_power (x := n x) (H.ring.refl _)
    obtain rfl := hp.unique hp'
    refine ⟨p,lp,hp,z,l,hz,q,?_,r,?_,e,g⟩
    · rw [← e]
      exact H.ring.trans (H.ring.le_mul_of_pos_right _ ((H.ring.pos_iff _).mpr hp.ne_zero))
        (H.ring.trans (H.ring.le_add_right _ _) (H.ring.trans
          (H.ring.le_mul_of_pos_right _ ((H.ring.pos_iff _).mpr hz.ne_zero))
          (H.ring.le_add_right _ _)))
    · rw [← e]; exact H.ring.le_add_left _ _

def StepSig (R : Ops D) (Γ : Ctx D) (S : Γ.X → Rule D) :=
  ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {k a b : Fn Δ},
    Num R Δ k → Num R Δ a → Num R Δ b → Sig R Δ (fun x => S (r x) (k x) (a x) (b x))

variable {S : Γ.X → Rule D}

theorem StepSig.lift (h : StepSig R Γ S) (e : Ext Δ Γ r) :
    StepSig R Δ (fun x => S (r x)) := fun d => h (e.comp d)

theorem Num.rows (hC : Num R Γ C) (hn : Num R Γ n)
    (ha : Num R Γ a) (hd : Num R Γ k) (hb : Num R Γ b) (H : R.Models i)
    (hS : StepSig R Γ S) :
    Sig R Γ (fun x => Rows H (C x) (n x) (S x) (a x) (k x) (b x)) := by
  unfold Rows
  apply (hd.le hC.len).yes.and
  apply hC.twice.bind
  intro Δ r e t ht
  have hD := hd.lift e
  have hN := hn.lift e
  have hc := hC.lift e
  apply (ht.len.le (hN.slot hD.succ H)).yes.and
  apply (ht.fetch hc hN (Num.zero _ _) (ha.lift e) H).and
  apply (ht.fetch hc hN hD (hb.lift e) H).and
  apply hc.allPos
  have hk := Num.last R Δ
  have ht' := ht.lift Δ.ext
  have hd' := hD.lift Δ.ext
  have hn' := hN.lift Δ.ext
  have hc' := hc.lift Δ.ext
  refine Sig.congr ((hd'.le hk).yes.or (hn'.bind
    (F := fun y u => ∃ v, R.le v (n (r y.1)) ∧
      Fetch H (C (r y.1)) (n (r y.1)) (t y.1) y.2 u ∧
      Fetch H (C (r y.1)) (n (r y.1)) (t y.1) (R.succ y.2) v ∧
        S (r y.1) y.2 u v) ?_)) ?_
  · intro Θ s f u hu
    apply (hn'.lift f).bind
    intro Λ q g v hv
    have w := f.comp g
    have first := (ht'.lift w).fetch (hc'.lift w) (hn'.lift w) (hk.lift w) (hu.lift g) H
    have second := (ht'.lift w).fetch (hc'.lift w) (hn'.lift w) (hk.succ.lift w) hv H
    exact first.and (second.and (hS (e.comp (Δ.ext.comp w)) (hk.lift w) (hu.lift g) hv))
  · intro y
    by_cases l : R.le (k (r y.1)) y.2 <;> simp [l]

/-- A constant parameter that need not be standard. -/
theorem Ctx.withNum {σ : Val D} {x : Γ.X} (h : Γ.sat σ x) (v : D)
    {Q : Prop}
    (k : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {τ : Val D} {y : Δ.X}, Δ.sat τ y → r y = x → Num R Δ (fun _ => v) → Q) : Q :=
  k (Γ.addExt v) (Ctx.addSat h v) rfl (Num.param Γ R v)

def Ctx.unit (D : Type) : Ctx D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩

theorem Ctx.start (R : Ops D) : (Ctx.unit D).sat (fun _ => R.zero) () := trivial

end SIT.FragDef
