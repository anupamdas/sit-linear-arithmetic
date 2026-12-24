import SIT.FragScanCuts

/-!
# Induction along prefixes of a fixed nonstandard word

The stage quantifies over all cuts of the given word, using the sharp
position scan. Its conclusion may be given by a one-sided first-level
formula. This deliberately avoids a universal quantifier over arbitrary
shorter words.
-/

namespace SIT.FragDef
open FragScan Semantics FragTable
variable {m : Model} {Γ : Ctx m.D} {w : WFn m.h Γ}

theorem WNum.allPref (hw : WNum m.h Γ w) {P : Γ.X → m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      WNum m.h Δ u → Both m.O Δ (fun x => P (r x) (u x))) :
    Both m.O Γ (fun x => ∀ p, Pref p (w x) → P x p) := by
  refine (hw.eachCut (Nat.le_refl _) (F := fun x p _ => P x p)
    (by intro Δ r e u v hu _; exact hp e hu)).congr ?_
  intro x
  exact ⟨fun h p ⟨q,e⟩ => h p q e,fun h p q e => h p ⟨q,e⟩⟩

theorem WNum.wordInduction {σ : Val m.D} {x : Γ.X} (hw : WNum m.h Γ w) (hx : Γ.sat σ x)
    {P : m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {u : WFn m.h Δ},
      WNum m.h Δ u → Sig m.O Δ (fun y => P (u y)))
    (start : P m.stream.empty)
    (step : ∀ u a, Pref (u ⋄ a) (w x) → One a → P u → P (u ⋄ a)) : P (w x) := by
  let F (y : Γ.X) (j : m.D) := ∀ u v, w y = u ⋄ v → m.h.size u = j → P u
  have defF : Sig m.O Γ.push (fun y => F y.1 y.2) := by
    apply (hw.lift Γ.ext).allCut (Nat.le_refl _) (F := fun (y : Γ.push.X) u _ => m.h.size u = y.2 → P u)
    intro Δ r e u v hu _
    refine ((hu.size.eq ((Num.last m.O Γ).lift e)).no.or (hp (Γ.ext.comp e) hu)).congr ?_
    intro y
    by_cases h : m.h.size (u y) = (r y).2 <;> simp [h]
  have ini : F x m.O.zero := by
    intro u _ _ e
    rw [← m.h.emb_zero] at e
    rw [(m.h.size_zero_iff (Nat.le_refl _) _).mp e]
    exact start
  have nex : ∀ j, F x j → F x (m.O.succ j) := by
    intro j h p v eq e
    have ne : p ≠ m.stream.empty := by
      intro em
      rw [em, m.h.size_empty (Nat.le_refl _), m.h.emb_zero] at e
      exact m.h.discrete.succ_ne_zero j e.symm
    obtain ⟨u,a,rfl,ha⟩ := last ne
    rw [m.h.size_cat (Nat.le_refl _),m.h.size_one (Nat.le_refl _) ha,
      m.h.add_eq,m.h.emb_one] at e
    exact step u a ⟨v,eq⟩ ha (h u (a ⋄ v) (eq.trans (assoc ..)) (m.h.discrete.add_cancel e))
  exact induct m.h (Nat.le_refl _) hx (F := F) defF ini nex _ _ _
    (rightId (w x)).symm rfl

end SIT.FragDef

namespace SIT.FragScan
open FragTable FragDef
variable {m : Model}

theorem wordInduction (w : m.R.Word) {P : m.R.Word → Prop}
    (hp : ∀ {Δ : Ctx m.D} {u : WFn m.h Δ}, WNum m.h Δ u → Sig m.O Δ (fun y => P (u y)))
    (start : P m.stream.empty)
    (step : ∀ u a, Pref (u ⋄ a) w → One a → P u → P (u ⋄ a)) : P w := by
  let Γ : Ctx m.D := ⟨Unit,0,fun _ _ => True,fun _ _ _ _ => trivial⟩
  have sat : Γ.sat (fun _ => m.O.zero) () := trivial
  apply Ctx.withWord (H := m.h) sat w
  intro Δ r _ τ y hy hw
  exact hw.wordInduction hy (P := P) (fun {_ _} _ {_} h => hp h) start step

end SIT.FragScan
