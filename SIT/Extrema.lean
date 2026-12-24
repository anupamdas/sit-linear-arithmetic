import SIT.PowerInd
import SIT.Terms

/-!
# Extrema for bounded definable predicates

To obtain strong induction, a spare variable ranges below the induction
stage before the formula's variable 0 is rebound. A maximum in a bounded
interval is obtained by minimizing the difference from the upper bound.
-/

namespace SIT.Semantics.RingOps

open Form DSL

variable {D : Type} {M : Str D} (R : RingOps M) (ind : M.Induction) {P : D → Prop}
include R ind

/-- Strong induction with arbitrary parameters and an explicit bounded
    definition of the inductive property. -/
theorem strong_bounded (σ : Val D) (a : Fm) (hb : a.bounded = true) (hf : 1 ∉ a.vars)
    (hp : ∀ x, M.sat (set σ 0 x) a ↔ P x)
    (step : ∀ x, (∀ u, R.LT u x → P u) → P x) : ∀ x, P x := by
  let j := spare (0 :: 1 :: a.vars)
  have hj : j ∉ 0 :: 1 :: a.vars := spare_not_mem _
  simp only [List.mem_cons, not_or] at hj
  refine R.strong_of_segment ind σ (bd j 0 (bd 0 j a)) ?_ ?_ ?_ step
  · simp [bounded, hb, hj.1, Ne.symm hj.1]
  · simp [vars, hf, Ne.symm hj.2.1]
  intro d
  have erase (u x : D) : M.sat (set (set (set σ 0 d) j u) 0 x) a ↔ P x := by
    refine Iff.trans (M.sat_free a ?_) (hp x)
    intro i hi
    have h : i ≠ j := by
      rintro rfl
      exact hi (fresh_of_not_mem_vars hj.2.2)
    by_cases h0 : i = 0 <;> simp [set,h,h0]
  simp only [Str.sat, set_other hj.1, set_other (Ne.symm hj.1), set_self, erase]
  exact ⟨fun h x hx => h x hx x (R.refl x), fun h _ hu x hx => h x (R.trans hx hu)⟩

theorem least_witness (σ : Val D) (a : Fm) (hb : a.bounded = true) (hf : 1 ∉ a.vars)
    (hp : ∀ x, M.sat (set σ 0 x) a ↔ P x) (ex : ∃ x, P x) :
    ∃ y, P y ∧ ∀ x, P x → M.le y x := by
  apply Classical.byContradiction
  intro hn
  have none : ∀ x, ¬ P x := by
    refine R.strong_bounded ind σ (neg a) hb hf (fun x => not_congr (hp x)) ?_
    intro x ih hx
    exact hn ⟨x,hx, fun y hy => R.le_of_not_lt (fun h => ih y h hy)⟩
  exact ex.elim none

/-- Minimize the distance to the bound. The auxiliary name j saves
    the distance before variable 0 is reused for a potential witness. -/
theorem greatest_witness (σ : Val D) (a : Fm) (hb : a.bounded = true) (hf : 1 ∉ a.vars)
    (hp : ∀ x, M.sat (set σ 0 x) a ↔ P x) (ex : ∃ x, P x)
    (b : D) (hle : ∀ x, P x → M.le x b) :
    ∃ y, P y ∧ ∀ x, P x → M.le x y := by
  let k := spare (0 :: 1 :: a.vars)
  let j := spare (k :: 0 :: 1 :: a.vars)
  have hk : k ∉ 0 :: 1 :: a.vars := spare_not_mem _
  have hj : j ∉ k :: 0 :: 1 :: a.vars := spare_not_mem _
  simp only [List.mem_cons, not_or] at hj hk
  let q := bd j 0 (imp (Form.eq j 0)
    (neg (bd 0 k (neg (conj (atom (.add j 0 k)) a)))))
  let Q := fun d => ∃ x, M.le x b ∧ R.addFn d x = b ∧ P x
  have qb : q.bounded = true := by
    simp [q, bounded, Form.eq, conj, hb, hj.2.1, Ne.symm hk.1]
  have qf : 1 ∉ q.vars := by
    simp [q, vars, Form.eq, conj, Atom.vars, hf, Ne.symm hj.2.2.1, Ne.symm hk.2.1]
  have qp (d : D) : M.sat (set (set σ k b) 0 d) q ↔ Q d := by
    have erase (u x : D) : M.sat (set (set (set (set σ k b) 0 d) j u) 0 x) a ↔ P x := by
      refine Iff.trans (M.sat_free a ?_) (hp x)
      intro i hi
      have e : i ≠ j := fun e => hi (e.symm ▸ fresh_of_not_mem_vars hj.2.2.2)
      have f : i ≠ k := fun f => hi (f.symm ▸ fresh_of_not_mem_vars hk.2.2)
      by_cases h0 : i = 0 <;> simp [set,e,f,h0]
    simp only [q, Str.sat, Str.sat_conj, Form.eq, Str.atomic, R.add_iff, erase,
      set_other hj.2.1, set_other (Ne.symm hj.2.1), set_other hk.1,
      set_other (Ne.symm hj.1), set_self]
    constructor
    · intro h
      simpa [Q] using h d (R.refl d) rfl
    · rintro ⟨x,hx,e,p⟩ u _ rfl h
      exact h x hx ⟨e,p⟩
  have lift (x : D) (p : P x) : ∃ d, R.addFn d x = b ∧ Q d := by
    obtain ⟨d,e⟩ := (R.le_iff _ _).mp (hle x p)
    rw [R.add_comm] at e
    exact ⟨d,e,x,hle x p,e,p⟩
  obtain ⟨x,p⟩ := ex
  obtain ⟨d,_,e⟩ := lift x p
  obtain ⟨w,⟨y,_,he,hy⟩,m⟩ := R.least_witness ind (set σ k b) q qb qf qp ⟨d,e⟩
  refine ⟨y,hy,fun z h => ?_⟩
  obtain ⟨u,eu,hu⟩ := lift z h
  apply (R.add_le_left z y w).mp
  rw [he,← eu]
  exact (R.add_le w u z).mpr (m u hu)

end SIT.Semantics.RingOps
