import SIT.Validity

/-! A semantic form of the bounded induction axiom. Both the formula
and the side conditions are explicit. The step may use arbitrary
elements of the structure. -/

namespace SIT.Semantics.Str

variable {D : Type} {M : Str D}

theorem induct (ind : M.Induction) (σ : Val D) (a : Fm)
    (hb : a.bounded = true) (hf : 1 ∉ a.vars)
    (start : ∀ d, M.zero d → M.sat (set σ 0 d) a)
    (step : ∀ d e, M.succ d e → M.sat (set σ 0 d) a → M.sat (set σ 0 e) a)
    (d : D) : M.sat (set σ 0 d) a := by
  have erase (i j : D) :
      M.sat (set (set σ 1 i) 0 j) a ↔ M.sat (set σ 0 j) a := by
    apply M.sat_free
    intro k hk
    have h : k ≠ 1 := by
      intro he
      subst k
      exact hk (Form.fresh_of_not_mem_vars hf)
    simp [set, h]
  have ax := ind a hb hf σ
  simp only [Form.inductionAx, Form.eq, sat, sat_conj, atomic, set_self,
    set_other (by decide : 1 ≠ 0), erase] at ax
  exact ax ⟨start, fun i hi j hij => step i j hij (hi i rfl)⟩ d

end SIT.Semantics.Str
