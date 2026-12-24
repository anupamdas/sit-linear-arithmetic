import SIT.Functional

/-! Local uniform bounds for the graph reading of functional Δ₀.
All subcalculations are covered, including inside term-bounded scopes.
The majorising assignment can take the induction variable at the
target, with every other variable a parameter. -/
namespace SIT.Presentation
open Functional Semantics
variable {D : Type} {R : Ops D} {σ τ : Val D} {u v c : D}

def Major (R : Ops D) (σ τ : Val D) := ∀ j, R.le (σ j) (τ j)

theorem Major.update (h : Major R σ τ) (x : Nat) (g : R.le u v) :
    Major R (set σ x u) (set τ x v) := by
  intro j
  by_cases e : j = x
  · simpa [e]
  simpa [e] using h j

def Fits (R : Ops D) (c : D) (σ : Val D) : Term → Prop
  | .var x => R.le (σ x) c
  | .zero => R.le R.zero c
  | .one => R.le R.one c
  | .succ t => R.le (R.eval σ (.succ t)) c ∧ Fits R c σ t
  | .add s t => R.le (R.eval σ (.add s t)) c ∧ Fits R c σ s ∧ Fits R c σ t
  | .mul s t => R.le (R.eval σ (.mul s t)) c ∧ Fits R c σ s ∧ Fits R c σ t

def Covers (R : Ops D) (c : D) (σ : Val D) : Formula → Prop
  | .eq s t | .le s t => Fits R c σ s ∧ Fits R c σ t
  | .imp a b | .iff a b => Covers R c σ a ∧ Covers R c σ b
  | .neg a => Covers R c σ a
  | .all .. | .ex .. => False
  | .ball x t a | .bex x t a => Fits R c σ t ∧
      ∀ d, R.le d (R.eval σ t) → Covers R c (set σ x d) a

theorem Fits.bound {t : Term} (f : Fits R c σ t) : R.le (R.eval σ t) c := by
  cases t <;> first | exact f | exact f.1

variable (h : R.Discrete)
include h

theorem eval_mono (e : Major R σ τ) (t : Term) :
    R.le (R.eval σ t) (R.eval τ t) := by
  induction t with
  | var x => exact e x
  | zero | one => exact h.refl _
  | succ t ih => exact (h.add_le _ _ _).mp ih
  | add s t ih jh =>
    rw [Ops.eval,Ops.eval]
    refine h.trans ((h.add_le _ _ _).mp ih) ?_
    rw [h.add_comm,h.add_comm _ (R.eval τ t)]
    exact (h.add_le _ _ _).mp jh
  | mul s t ih jh =>
    rw [Ops.eval,Ops.eval]
    refine h.trans (h.mul_mono _ ih) ?_
    rw [h.mul_comm,h.mul_comm _ (R.eval τ t)]
    exact h.mul_mono _ jh

private theorem pool (u v : D) : ∃ w, R.le u w ∧ R.le v w := by
  rcases h.total u v with a|a
  · exact ⟨_,a,h.refl _⟩
  exact ⟨_,h.refl _,a⟩

theorem term_bound (τ : Val D) (t : Term) :
    ∃ b, ∀ {σ c}, Major R σ τ → R.le b c → Fits R c σ t := by
  induction t with
  | var x => exact ⟨τ x,fun e g => h.trans (e x) g⟩
  | zero => exact ⟨R.zero,fun _ g => g⟩
  | one => exact ⟨R.one,fun _ g => g⟩
  | succ t ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨w,e,f⟩ := pool h b (R.eval τ (.succ t))
    exact ⟨w,fun g j => ⟨h.trans (eval_mono h g _) (h.trans f j),hb g (h.trans e j)⟩⟩
  | add s t ih jh =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨a,ha⟩ := jh
    obtain ⟨w,e,f⟩ := pool h b a
    refine ⟨R.add w (R.eval τ (.add s t)),fun g j => ?_⟩
    all_goals
      have hw := h.trans ((h.le_iff _ _).mpr ⟨_,rfl⟩) j
      refine ⟨h.trans (eval_mono h g _) (h.trans ?_ j),hb g (h.trans e hw),ha g (h.trans f hw)⟩
      exact (h.le_iff _ _).mpr ⟨_,h.add_comm ..⟩
  | mul s t ih jh =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨a,ha⟩ := jh
    obtain ⟨w,e,f⟩ := pool h b a
    refine ⟨R.add w (R.eval τ (.mul s t)),fun g j => ?_⟩
    all_goals
      have hw := h.trans ((h.le_iff _ _).mpr ⟨_,rfl⟩) j
      refine ⟨h.trans (eval_mono h g _) (h.trans ?_ j),hb g (h.trans e hw),ha g (h.trans f hw)⟩
      exact (h.le_iff _ _).mpr ⟨_,h.add_comm ..⟩

theorem formula_bound (τ : Val D) (a : Formula) (ba : a.bounded = true) :
    ∃ b, ∀ {σ c}, Major R σ τ → R.le b c → Covers R c σ a := by
  induction a generalizing τ with
  | all | ex => contradiction
  | eq s t | le s t =>
    obtain ⟨b,hb⟩ := term_bound h τ s
    obtain ⟨a,ha⟩ := term_bound h τ t
    obtain ⟨w,e,f⟩ := pool h b a
    exact ⟨w,fun g j => ⟨hb g (h.trans e j),ha g (h.trans f j)⟩⟩
  | neg a ih => exact ih τ ba
  | imp a b ih jh | iff a b ih jh =>
    rw [Formula.bounded,Bool.and_eq_true] at ba
    obtain ⟨u,hu⟩ := ih τ ba.1
    obtain ⟨v,hv⟩ := jh τ ba.2
    obtain ⟨w,e,f⟩ := pool h u v
    exact ⟨w,fun g j => ⟨hu g (h.trans e j),hv g (h.trans f j)⟩⟩
  | ball x t a ih | bex x t a ih =>
    rw [Formula.bounded,Bool.and_eq_true] at ba
    obtain ⟨u,hu⟩ := term_bound h τ t
    obtain ⟨v,hv⟩ := ih (set τ x (R.eval τ t)) ba.2
    obtain ⟨w,e,f⟩ := pool h u v
    exact ⟨w,fun g j => ⟨hu g (h.trans e j),fun _ r =>
      hv (g.update _ (h.trans r (eval_mono h g _))) (h.trans f j)⟩⟩

end SIT.Presentation
