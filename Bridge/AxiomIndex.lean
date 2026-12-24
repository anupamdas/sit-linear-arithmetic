import Bridge.AxiomFrame

/-! Enumeration of template letters for the auxiliary completeness theorem.
This is purely external. The ordinary word encoding is unchanged. -/
namespace SIT.Sharp.Recast.Axiom.Term
open Words

private def stamp : Term → Fm
  | name i => .atom (.zero i)
  | arg i => .atom (.eq i i)
  | matrix => .atom (.le 0 0)
  | lit i => .atom (.succ i i)
  | one d a => .all (digit d) (stamp a)
  | two d a b => .bd (digit d) 0 (.imp (stamp a) (stamp b))
  | three d a b c => .bd (digit d) 1 (.imp (stamp a) (.imp (stamp b) (stamp c)))

private theorem stamp_inj {a b : Term} (e : stamp a = stamp b) : a = b := by
  induction a generalizing b with
  | name | arg | matrix | lit => cases b <;> simp_all [stamp]
  | one _ _ ha =>
    cases b <;> simp [stamp] at e ⊢
    exact ⟨digit_inj e.1,ha e.2⟩
  | two _ _ _ ha hb =>
    cases b <;> simp [stamp] at e ⊢
    exact ⟨digit_inj e.1,ha e.2.1,hb e.2.2⟩
  | three _ _ _ _ ha hb hc =>
    cases b <;> simp [stamp] at e ⊢
    exact ⟨digit_inj e.1,ha e.2.1,hb e.2.2.1,hc e.2.2.2⟩

instance : Aux.Index Term := ⟨fun t => code (stamp t),fun e => stamp_inj (code_inj e)⟩

end SIT.Sharp.Recast.Axiom.Term
