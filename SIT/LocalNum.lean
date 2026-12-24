import SIT.Local

/-! Atomic tests with parameters already named in a bounded context. -/

namespace SIT.Local
open Semantics Form

variable {m : Param.Model} {Γ : Ctx m} {a b c : Γ.X → m.D}

theorem Num.eq (ha : Num Γ a) (hb : Num Γ b) :
    Pred Γ (fun x => a x = b x) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  refine ⟨.atom (.eq i j), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj]
  · intro k hk
    simp [Fresh, Atom.vars, show k ≠ i from fun e => hk (e ▸ hi),
      show k ≠ j from fun e => hk (e ▸ hj)]
  · intro σ x hx
    simp only [Str.sat, Str.atomic, ai σ x hx, bj σ x hx]

theorem Num.le (ha : Num Γ a) (hb : Num Γ b) :
    Pred Γ (fun x => m.M.le (a x) (b x)) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  refine ⟨.atom (.le i j), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj]
  · intro k hk
    simp [Fresh, Atom.vars, show k ≠ i from fun e => hk (e ▸ hi),
      show k ≠ j from fun e => hk (e ▸ hj)]
  · intro σ x hx
    simp only [Str.sat, Str.atomic, ai σ x hx, bj σ x hx]

theorem Num.add (ha : Num Γ a) (hb : Num Γ b) (hc : Num Γ c) :
    Pred Γ (fun x => m.R.addFn (a x) (b x) = c x) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  obtain ⟨k, hk, fk, ck⟩ := hc
  refine ⟨.atom (.add i j k), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj, Ne.symm fk]
  · intro l hl
    simp [Fresh, Atom.vars, show l ≠ i from fun e => hl (e ▸ hi),
      show l ≠ j from fun e => hl (e ▸ hj), show l ≠ k from fun e => hl (e ▸ hk)]
  · intro σ x hx
    simp only [Str.sat, Str.atomic, ai σ x hx, bj σ x hx, ck σ x hx, m.R.add_iff]

theorem Num.mul (ha : Num Γ a) (hb : Num Γ b) (hc : Num Γ c) :
    Pred Γ (fun x => m.R.mulFn (a x) (b x) = c x) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  obtain ⟨j, hj, fj, bj⟩ := hb
  obtain ⟨k, hk, fk, ck⟩ := hc
  refine ⟨.atom (.mul i j k), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi, Ne.symm fj, Ne.symm fk]
  · intro l hl
    simp [Fresh, Atom.vars, show l ≠ i from fun e => hl (e ▸ hi),
      show l ≠ j from fun e => hl (e ▸ hj), show l ≠ k from fun e => hl (e ▸ hk)]
  · intro σ x hx
    simp only [Str.sat, Str.atomic, ai σ x hx, bj σ x hx, ck σ x hx, m.R.mul_iff]

theorem Num.zero (ha : Num Γ a) : Pred Γ (fun x => a x = m.R.emb 0) := by
  obtain ⟨i, hi, fi, ai⟩ := ha
  refine ⟨.atom (.zero i), rfl, ?_, ?_, ?_⟩
  · simp [vars, Atom.vars, Ne.symm fi]
  · intro k hk
    simp [Fresh, Atom.vars, show k ≠ i from fun e => hk (e ▸ hi)]
  · intro σ x hx
    simp only [Str.sat, Str.atomic, ai σ x hx, m.R.zero]

end SIT.Local
