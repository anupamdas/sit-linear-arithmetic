import SIT.FragCheckPreserveStep
import SIT.FragPosRows

/-!
# Internal preservation under coherent pruning at all positive levels

A relation may have parameters from the model, including a table of
literal replacements. The induction compares factors of just the two
words in the pair under consideration. There is no global bound assumed
on any other replacement. An arbitrary relation with the one-step laws
must still have a definable complement for the induction below.
-/
namespace SIT.FragCheck.Guarded
open FragTable FragScan FragDef FragMatrixScan FragPresentation Words
open Fold (W)
open Pattern (Occurs)
variable {m : Model} {Γ : Ctx m.D} {p q : WFn m.h Γ}

theorem typed_def (hp : WNum m.h Γ p) (hq : WNum m.h Γ q) :
    Both m.O Γ (fun x => Typed (p x) (q x)) := by
  refine ((Grammar.tallies.form_def hp).and ((Grammar.tallies.form_def hq).and
    (((well_bounds_def m hp).imp (well_bounds_def m hq)).and
      (hp.absent.imp hq.absent)))).congr ?_
  intro x
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.src,h.dst,h.wf,h.fresh⟩⟩

theorem signs_def (hp : WNum m.h Γ p) (hq : WNum m.h Γ q) (L : Fm) (k : Nat) :
    Both m.O Γ (fun x => Signs L k (p x) (q x)) := by
  have d (j : Nat) (b : Bool) := (holds_def m L j b hp).imp (holds_def m L j b hq)
  induction k with
  | zero =>
    refine ((d 0 true).and (d 0 false)).congr ?_
    intro x
    constructor
    · intro a j hj b
      obtain rfl := Nat.eq_zero_of_le_zero hj
      cases b
      · exact a.2
      · exact a.1
    · exact fun h => ⟨h 0 (Nat.le_refl _) true,h 0 (Nat.le_refl _) false⟩
  | succ i ih =>
    refine (ih.and ((d (i+1) true).and (d (i+1) false))).congr ?_
    intro x
    constructor
    · rintro ⟨h,b,c⟩ j hj z
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · cases z
        · exact c
        · exact b
      · exact h j (Nat.le_of_lt_succ lt) z
    · exact fun h => ⟨fun j le => h j (Nat.le_succ_of_le le),
        h _ (Nat.le_refl _) true,h _ (Nat.le_refl _) false⟩

theorem preserves_def (hp : WNum m.h Γ p) (hq : WNum m.h Γ q) (L : Fm) (k : Nat) :
    Both m.O Γ (fun x => Preserves L k (p x) (q x)) :=
  (typed_def hp hq).and (signs_def hp hq L k)

def Negative (m : Model) (Γ : Ctx m.D) (S : W m → W m → Prop) :=
  ∀ {Δ : Ctx m.D} {r : Δ.X → Γ.X}, Ext Δ Γ r → ∀ {a b : WFn m.h Δ},
    WNum m.h Δ a → WNum m.h Δ b → Sig m.O Δ (fun x => ¬S (a x) (b x))

variable {σ : Semantics.Val m.D} {x : Γ.X} {S : W m → W m → Prop}
    {L : Fm} {a b : W m}
local notation "hi" => (Nat.le_refl 1)

theorem preserve (hx : Γ.sat σ x) (ds : Negative m Γ S)
    (step : ∀ a b, S a b → Shape L S a b) (h : S a b) (k : Nat) :
    Preserves L k a b := by
  apply Ctx.withWord (H := m.h) hx a
  intro Δ r e τ y hy ha
  apply Ctx.withWord (H := m.h) hy b
  intro Θ s f υ z hz hb
  let Q (a' : W m) := ∀ b' : W m, Occurs m.stream b' b → S a' b' → Preserves L k a' b'
  have df {Ξ : Ctx m.D} {t : Ξ.X → Θ.X} (u : Ext Ξ Θ t) {w : WFn m.h Ξ}
      (hw : WNum m.h Ξ w) : Sig m.O Ξ (fun j => Q (w j)) := by
    apply (hb.lift u).allFactor hi (P := fun j v => S (w j) v → Preserves L k (w j) v)
    intro Υ v g p hp
    exact ((ds (e.comp (f.comp (u.comp g))) (hw.lift g) hp).or
      (preserves_def (hw.lift g) hp L k).yes).congr
        (fun _ => Classical.or_iff_not_imp_left.trans (by simp))
  have next (c : W m) (_ : Occurs m.stream c a)
      (ih : ∀ d, Occurs m.stream d c → m.R.LT d.scale c.scale → Q d) : Q c := by
    intro d hd cd
    apply (step c d cd).preserves
    intro u v h uv hv
    exact ih u uv.1 uv.2 v (hv.trans hd) h
  exact (ha.lift f).inductFactor hi hz (P := fun _ => Q) df next b (.self _ _) h

/-- The displayed relation can in particular be an ordinary store of
    word pairs. No uniqueness assumption on that store is needed. -/
theorem preserve_lookup {t : W m}
    (step : ∀ a b, m.stream.lookup t a b → Shape L (m.stream.lookup t) a b)
    (h : m.stream.lookup t a b) (k : Nat) :
    Preserves L k a b := by
  apply Ctx.withWord (H := m.h) (Memory.sat m) t
  intro Δ r e τ y hy ht
  refine preserve hy (m := m) ?_ step h k
  intro Θ s f u v hu hv
  exact ((ht.lift f).lookup hu hv hi).no

theorem matrix_lookup {t : W m}
    (step : ∀ a b, m.stream.lookup t a b → Shape L (m.stream.lookup t) a b)
    (h : m.stream.lookup t a b) {i : Nat} (ha : matrix m L i a) :
    matrix m L i b :=
  (preserve_lookup step h i).matrix (Nat.le_refl _) ha

end SIT.FragCheck.Guarded
