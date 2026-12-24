import SIT.FragPosLines
import SIT.FragCheckWindows

/-!
# Induction over the actual factors of a word

The induction variable is a bound on the token length. All factors shorter
than the bound are checked by two nested sharp scans, so a one-sided body
suffices. There is no universal scan over arbitrary words up to a code.
-/
namespace SIT.FragCheck.Pattern.Occurs
variable {W : Type} {s : Lines.Stream W} {a b c : W}

theorem trans (h : Occurs s a b) (g : Occurs s b c) : Occurs s a c := by
  obtain ⟨u,v,rfl⟩ := g
  exact (h.left v).right u

end SIT.FragCheck.Pattern.Occurs

namespace SIT.FragDef
open FragBuss Semantics FragCheck.Pattern
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D}
    {t : WFn H Γ} {σ : Val D} {x : Γ.X} {P : Γ.X → H.ring.Word → Prop}

local notation "St" h => FragWord.stream H.ring (H.ind.weak h)

theorem WNum.allFactor (ht : WNum H Γ t) (hi : 1 ≤ i)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
      WNum H Δ a → Sig R Δ (fun x => P (r x) (a x))) :
    Sig R Γ (fun x => ∀ a, Occurs (St hi) a (t x) → P x a) := by
  refine (ht.allSubword hi (G := fun x _ a _ => P x a)
    (fun {_ _} e {_ _ _} _ ha _ => hf e ha)).congr ?_
  intro x
  constructor
  · rintro h a ⟨l,r,he⟩
    exact h l a r (he.trans ((St hi).assoc l a r).symm)
  · intro h l a r he
    exact h a ⟨l,r,he.trans ((St hi).assoc l a r)⟩

theorem WNum.inductFactors (ht : WNum H Γ t) (hi : 1 ≤ i) (hx : Γ.sat σ x)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
      WNum H Δ a → Sig R Δ (fun y => P (r y) (a y)))
    (step : ∀ a, Occurs (St hi) a (t x) →
      (∀ b, Occurs (St hi) b (t x) → H.ring.LT b.scale a.scale → P x b) → P x a) :
    ∀ a, Occurs (St hi) a (t x) → P x a := by
  let Q (y : Γ.X) (j : D) := ∀ a, Occurs (St hi) a (t y) → H.ring.LT (H.size a) j → P y a
  have hq : Sig R Γ.push (fun y => Q y.1 y.2) := by
    apply (ht.lift Γ.ext).allFactor hi (P := fun (y : Γ.push.X) a =>
      H.ring.LT (H.size a) y.2 → P y.1 a)
    intro Δ r e a ha
    refine ((ha.size.lt H ((Num.last R Γ).lift e)).no.or (hf (Γ.ext.comp e) ha)).congr ?_
    intro y
    constructor
    · exact fun h lt => h.resolve_left (fun n => n lt)
    · intro h
      exact Classical.or_iff_not_imp_left.mpr (fun g => h (Classical.byContradiction g))
  have hz : Q x R.zero := by
    intro a _ lt
    exact False.elim (lt (H.emb_zero ▸ H.ring.least _))
  have hs : ∀ j, Q x j → Q x (R.succ j) := by
    intro j ih a ha lt
    have eq : R.succ j = H.ring.addFn j (H.ring.emb 1) := by rw [H.add_eq,H.emb_one]; rfl
    rw [eq] at lt
    apply step a ha
    intro c hc lc
    have d : H.ring.LT (H.size c) (H.size a) := fun g => lc ((H.size_le hi a c).mp g)
    exact ih c hc (H.ring.lt_of_lt_of_le d ((H.ring.lt_succ_iff _ _).mp lt))
  exact fun a ha => induct H hi hx (F := Q) hq hz hs _ a ha (H.ring.lt_succ _)

theorem WNum.inductFactor (ht : WNum H Γ t) (hi : 1 ≤ i) (hx : Γ.sat σ x)
    (hf : ∀ {Δ : Ctx D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a : WFn H Δ},
      WNum H Δ a → Sig R Δ (fun y => P (r y) (a y)))
    (step : ∀ a, Occurs (St hi) a (t x) →
      (∀ b, Occurs (St hi) b a → H.ring.LT b.scale a.scale → P x b) → P x a) :
    P x (t x) := by
  apply ht.inductFactors hi hx (P := P) hf _ _ (.self _ _)
  intro a ha ih
  exact step a ha (fun b hb => ih b (hb.trans ha))

end SIT.FragDef
