import SIT.ModelCredits

/-!
# Uniform bounded formula for the remaining credit

The standard list of paths expands to a fixed number of word and
number quantifiers. Every word scale, partial product and remaining
budget is bounded by the current budget. In particular the definition
uses no exponentiation symbol.
-/
namespace SIT.ModelMark
open Semantics RingOps Scan UniformB
open Param (Model Ctx Ext Proj WFun Fun)

variable {Γ : Ctx} {x w obj : WFun Γ} {t u v n : Fun Γ}

theorem mul_le_def (hn : Num Γ n) (hu : Num Γ u) (hv : Num Γ v) :
    Pred Γ (fun m e => m.M.le (m.R.mulFn (n m e) (u m e)) (v m e)) := by
  refine Pred.congr (p := fun m e => ∃ z, m.M.le z (v m e) ∧
      m.R.mulFn (n m e) (u m e) = z) ?_ (by simp)
  apply Pred.bex hv
  intro Δ ρ f z hz
  exact (hn.lift f).mul (hu.lift f) hz

theorem product_le_def (C : Nat) (hw : WNum Γ w) (hu : Num Γ u) (hv : Num Γ v) :
    Pred Γ (fun m e => m.M.le
      (m.R.mulFn (power m (w m e).scale C) (u m e)) (v m e)) := by
  induction C generalizing Γ with
  | zero => exact (hu.le hv).congr (by intro m e; simp [power,m.R.one_mul])
  | succ C ih =>
    refine Pred.congr (p := fun m e => ∃ z, m.M.le z (v m e) ∧
      m.R.mulFn (w m e).scale (u m e) = z ∧
      m.M.le (m.R.mulFn (power m (w m e).scale C) z) (v m e)) ?_ ?_
    · apply Pred.bex hv
      intro Δ ρ f z hz
      exact ((hw.scale.lift f).mul (hu.lift f) hz).and
        (ih (hw.lift f) hz (hv.lift f))
    · intro m e
      rw [power,m.R.mul_assoc]
      constructor
      · rintro ⟨z,_,rfl,h⟩
        exact h
      · intro h
        have lo := m.R.mul_le_mul_right (m.R.mulFn (w m e).scale (u m e))
          (power_ge_one (word_one (w m e)) C)
        rw [m.R.one_mul] at lo
        exact ⟨_,m.R.trans lo h,rfl,h⟩

/-- A definition of the pending predicate that accepts a fresh word
variable in any extension of the current context. -/
def Pending (Γ : Ctx) (Q : ∀ m, Γ.X m → m.R.Word → Prop) : Prop :=
  ∀ {Δ : Ctx} {ρ : Proj Δ Γ}, Ext Δ Γ ρ → ∀ {b : WFun Δ}, WNum Δ b →
    Pred Δ (fun m e => Q m (ρ m e) (b m e))

variable {Q : ∀ m, Γ.X m → m.R.Word → Prop}

theorem Pending.lift (h : Pending Γ Q) {Δ : Ctx} {ρ : Proj Δ Γ} (f : Ext Δ Γ ρ) :
    Pending Δ (fun m e => Q m (ρ m e)) := by
  intro Ω τ g b hb
  exact h (f.comp g) hb

namespace Tree

theorem reserve_cons_iff {T : Tree} {m : Model} {t u : m.D} {p : m.R.Word} {C : Nat}
    {s : Path} {ss : List Path} {Q : m.R.Word → Prop} :
    (∃ w : m.R.Word, m.M.le w.scale u ∧ ∃ v, m.M.le v u ∧
      m.M.le (m.R.mulFn (power m w.scale (C+1)) v) u ∧
      T.reserve m t p C ss (fun b => Q b ∧ ¬ T.hits m t w s b) v) ↔
      T.reserve m t p C (s :: ss) Q u := by
  constructor
  · exact fun ⟨w,_,v,_,h⟩ => ⟨w,v,h⟩
  · rintro ⟨w,v,hv,h⟩
    have lo := m.R.mul_le_mul (power_ge (word_one w) C) (reserve_one h)
    have lo' := m.R.mul_le_mul_right v (power_ge_one (word_one w) (C+1))
    rw [m.R.mul_one] at lo
    rw [m.R.one_mul] at lo'
    exact ⟨w,m.R.trans lo hv,v,m.R.trans lo' hv,hv,h⟩

theorem reserve_def (T : Tree) (C : Nat) (ss : List Path) (k : Constants Γ)
    (ht : Num Γ t) (hx : WNum Γ x) (hq : Pending Γ Q) (hv : Num Γ v) :
    Pred Γ (fun m e => T.reserve m (t m e) (x m e) C ss (Q m e) (v m e)) := by
  induction ss generalizing Γ with
  | nil =>
    simp only [reserve]
    refine (k.one.le hv).and ?_
    apply Pred.allWord k hx.scale
    intro Δ ρ f b hb
    exact (hq f hb).neg
  | cons s ss ih =>
    refine Pred.congr ?_ (fun _ _ => reserve_cons_iff)
    apply Pred.exWord k hv
    intro Δ ρ f w hw
    apply Pred.bex (hv.lift f)
    intro Λ τ g z hz
    refine (product_le_def (C+1) (hw.lift g) hz (hv.lift (f.comp g))).and ?_
    refine ih (k.lift (f.comp g)) (ht.lift (f.comp g)) (hx.lift (f.comp g)) ?_ hz
    intro Ω σ j b hb
    exact (hq ((f.comp g).comp j) hb).and
      (T.hits_def s (k.lift ((f.comp g).comp j)) (ht.lift ((f.comp g).comp j))
        (hw.lift (g.comp j)) hb).neg

theorem paid_def (T : Tree) (C : Nat) (ss : List Path) (k : Constants Γ)
    (ht : Num Γ t) (hx : WNum Γ x) (hq : Pending Γ Q) (ho : WNum Γ obj) (hv : Num Γ v) :
    Pred Γ (fun m e => T.paid m (t m e) (x m e) C ss (Q m e) (obj m e) (v m e)) := by
  refine Pred.congr (p := fun m e => ∃ z, m.M.le z (v m e) ∧
    m.M.le (m.R.mulFn (obj m e).scale z) (v m e) ∧
    T.reserve m (t m e) (x m e) C ss (Q m e) z) ?_ ?_
  · apply Pred.bex hv
    intro Δ ρ f z hz
    exact (mul_le_def (ho.scale.lift f) hz (hv.lift f)).and
      (T.reserve_def C ss (k.lift f) (ht.lift f) (hx.lift f) (hq.lift f) hz)
  · intro m e
    refine ⟨fun ⟨z,_,h⟩ => ⟨z,h⟩,?_⟩
    rintro ⟨z,le,h⟩
    have lo := m.R.mul_le_mul_right z (word_one (obj m e))
    rw [m.R.one_mul] at lo
    exact ⟨z,m.R.trans lo le,le,h⟩

end Tree
end SIT.ModelMark
