import SIT.Param
import SIT.One

/-!
# From model conditions to literal checks and distribution

Accuracy constrains the checker at pairs of standard numbers. Closure
under modus ponens additionally concerns arbitrary proof witnesses in each
model. Both conditions concern the same checker formula.
-/

namespace SIT.Param
open Semantics Form Words Graph Fixed

def Accurate (t : Test) : Prop :=
  ∀ (m : Model) (σ : Val m.D) (p a : Nat),
    σ 2 = m.R.emb a → σ 3 = m.R.emb p →
      (m.M.sat σ t.check ↔ Bound.Check Arithmetic.base p a)

def Closed (t : Test) : Prop :=
  ∀ (m : Model) (A B : Fm) (σ τ : Val m.D),
    σ 2 = m.R.emb (code (A.imp B)) → τ 2 = m.R.emb (code A) →
    m.M.sat σ t.check → m.M.sat τ t.check →
      ∃ ρ : Val m.D, ρ 2 = m.R.emb (code B) ∧ m.M.sat ρ t.check

variable {t : Test}

theorem Accurate.reflects (h : Accurate t) : (withChecker t).Reflects := by
  intro p a
  apply Canon.complete
  · refine ⟨Numeral.wf _ _, Numeral.wf _ _, ?_⟩
    split <;> exact t.wf
  intro D nd M hb ind σ
  let R := ringOps hb
  rw [Str.sat, R.toStandard.num_iff, Str.sat, R.toStandard.num_iff]
  intro ha hp
  have key := (h ⟨D, M, R, ind⟩ σ p a ha hp).trans Checker.checkCode_iff.symm
  split
  · next ht => exact key.mpr ht
  · next ht => exact fun hy => ht (key.mp hy)

/-- The assignment witnessing a box can be chosen independently of the
initial assignment, since the checker has only two possible free names. -/
theorem sat_box_iff (t : Test) (m : Model) (B : Fm) (σ : Val m.D) :
    m.M.sat σ ((withChecker t).box B) ↔
      ∃ ρ : Val m.D, ρ 2 = m.R.emb (code B) ∧ m.M.sat ρ t.check := by
  change m.M.sat σ (all 2 (imp (Numeral.num 2 (code B)) (ex 3 t.check))) ↔ _
  simp only [Str.sat, m.R.toStandard.num_iff, set_self, Str.sat_ex]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h _ rfl
    exact ⟨_, by simp, hv⟩
  · rintro ⟨ρ, hρ, hc⟩ z rfl
    refine ⟨ρ 3, (m.M.sat_free t.check ?_).mp hc⟩
    intro i hi
    by_cases h₂ : i = 2
    · simp [h₂, hρ]
    by_cases h₃ : i = 3
    · simp [h₃]
    exact (hi (t.fresh i h₂ h₃)).elim

theorem Closed.combines (h : Closed t) : (withChecker t).Combines := by
  intro A B
  apply Canon.complete
  · exact ⟨⟨Numeral.wf _ _, t.wf⟩, ⟨trivial, trivial, Numeral.wf _ _, t.wf⟩,
      ((withChecker t).wellFormed.box B).1⟩
  intro D nd M hb ind σ
  let R := ringOps hb
  let m : Model := ⟨D, M, R, ind⟩
  change M.sat σ (imp (conj (Numeral.num 2 (code (A.imp B))) t.check)
    (imp (Distribution.copy 2 3 4 5 (Numeral.num 2 (code A)) t.check)
      ((withChecker t).box B)))
  rw [Str.sat, Str.sat_conj, R.toStandard.num_iff, Str.sat]
  rintro ⟨hσ, hs⟩ hcopy
  let τ := set (set σ 2 (σ 4)) 3 (σ 5)
  have ht : M.sat τ (conj (Numeral.num 2 (code A)) t.check) :=
    hcopy (σ 4) rfl (σ 5) rfl
  rw [Str.sat_conj, R.toStandard.num_iff] at ht
  exact (sat_box_iff t m B σ).mpr (h m A B σ τ hσ ht.1 hs ht.2)

theorem Closed.d2 (h : Closed t) (A B : Fm) :
    Provable Arithmetic.base (imp ((withChecker t).box (A.imp B))
      (imp ((withChecker t).box A) ((withChecker t).box B))) :=
  (withChecker t).d2 h.combines A B

end SIT.Param
