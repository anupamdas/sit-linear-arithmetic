import SIT.LongWords
import SIT.LocalCat
import SIT.WordParam

/-!
# Unary variable names at arbitrary model scales

For the little-endian packing in Words a string of ticks ending in
the variable symbol has payload r and scale 16r, where r is a radix
place. The single multiplication test therefore suffices. The proofs
below also apply when no external natural number indexes the variable.
-/

namespace SIT.Semantics.RingOps.Word

variable {D : Type} {M : Str D} {R : RingOps M}

def isName (w : R.Word) : Prop := R.mulFn w.raw (R.emb 16) = w.scale

theorem isName.ne_zero {w : R.Word} (h : w.isName) : w.raw ≠ R.emb 0 := by
  intro hz
  apply w.scale_ne
  rw [← show R.mulFn w.raw (R.emb 16) = w.scale from h,hz,R.zero_mul]

theorem isName.scale_bound {w : R.Word} (h : w.isName) :
    M.le (R.emb 16) w.scale := by
  rw [← show R.mulFn w.raw (R.emb 16) = w.scale from h]
  exact R.le_mul_of_pos_left _ ((R.pos_iff _).mpr h.ne_zero)

theorem isName.ne_empty {w : R.Word} (h : w.isName) : w ≠ empty R := by
  rintro rfl
  exact h.ne_zero rfl

variable (ind : M.Induction)

theorem longVar_raw (p : R.Word) : (R.longVar ind p).raw = p.scale := by
  change R.addFn (R.emb 0) (R.mulFn p.scale (R.emb 1)) = p.scale
  rw [R.zero_add, R.mul_one]

theorem longVar_name (p : R.Word) : (R.longVar ind p).isName := by
  rw [isName, longVar_raw]
  rfl

include ind in
theorem isName.radix_raw {w : R.Word} (h : w.isName) : R.Radix w.raw := by
  have hs : R.Radix (R.emb 16) := (R.word [.v]).radix
  obtain ⟨q,hq,eq⟩ := R.radix_split ind hs w.radix h.scale_bound
  have he : w.raw = q := R.mul_cancel hs.1.1
    ((show R.mulFn w.raw (R.emb 16) = w.scale from h).trans
      (eq.symm.trans (R.mul_comm _ _)))
  exact he.symm ▸ hq

theorem name_iff (w : R.Word) : w.isName ↔ ∃ p : R.Word, w = R.longVar ind p := by
  constructor
  · intro h
    let p : R.Word := ⟨w.raw,R.emb 0,h.radix_raw ind,(R.pos_iff _).mpr h.ne_zero⟩
    refine ⟨p,ext (show R.mulFn w.raw (R.emb 16) = w.scale from h).symm ?_⟩
    exact (longVar_raw ind p).symm
  · rintro ⟨p,rfl⟩
    exact longVar_name ind p

theorem isName.clean {w : R.Word} (h : w.isName) : (R.stream ind).clean w := by
  obtain ⟨p,rfl⟩ := (name_iff ind w).mp h
  exact R.longVar_clean ind p

include ind in
theorem var_name (R : RingOps M) (i : Nat) : (R.word (Words.varWord i)).isName := by
  let ts := List.replicate i Words.Tok.tick
  have h := longVar_name ind (R.word ts)
  rw [R.longVar_standard, show ts.length = i from List.length_replicate ..] at h
  exact h

include ind in
theorem name_anchor {w : R.Word} {n : Nat} (h : w.code = R.emb n) :
    w.isName ↔ StringArithmetic.IsVar n := by
  rw [StringArithmetic.isVar_iff]
  constructor
  · intro hn
    obtain ⟨p,rfl⟩ := (name_iff ind w).mp hn
    have ub := R.trans p.scale_le_code (R.le_of_lt (R.longVar_gt ind p))
    rw [h] at ub
    obtain ⟨k,_,hk⟩ := R.small _ _ ub
    have hp := p.radix
    rw [hk,R.radix_standard,StringArithmetic.pow16_iff] at hp
    obtain ⟨i,rfl⟩ := hp
    rw [R.longVar_code,hk,R.mul_emb] at h
    exact ⟨i,by rw [StringArithmetic.pack_varWord, Nat.mul_comm]; exact (R.inj h).symm⟩
  · rintro ⟨i,rfl⟩
    have e := code_inj ind (h.trans (R.word_code _).symm)
    exact e.symm ▸ var_name ind R i

theorem isName.no_suffix {x y t : R.Word} (hx : x.isName) (hy : y.isName)
    (eq : y = cat ind x t) : t = empty R := by
  apply Classical.byContradiction
  intro nt
  obtain ⟨p, hp⟩ := (name_iff ind y).mp hy
  have hl : M.le x.scale (R.ticks p).scale := by
    apply (R.mul_le _ _ _ (show R.emb 16 ≠ R.emb 0 from (R.word [.v]).scale_ne)).mp
    have he : R.mulFn x.scale t.scale = R.mulFn (R.ticks p).scale (R.emb 16) :=
      congrArg scale (eq.symm.trans hp)
    rw [← he]
    exact R.mul_le_mul_left _ (R.radix_least t.radix (fun e => nt ((eq_empty _).mpr e)))
  obtain ⟨u,hu,_⟩ := compare_le ind (a := x) (c := R.ticks p)
    (d := R.word [.v]) (eq.symm.trans hp) hl
  have hr : R.addFn x.raw (R.mulFn x.scale u.raw) = R.emb 0 := congrArg raw hu.symm
  exact hx.ne_zero ((R.add_eq_zero _ _).mp hr).1

/-- No legal variable name is a proper prefix of another. -/
theorem name_prefix {x a y b : R.Word} (hx : x.isName) (hy : y.isName)
    (h : cat ind x a = cat ind y b) : x = y ∧ a = b := by
  rcases compare ind h with ⟨u,hu,he⟩ | ⟨u,hu,he⟩
  · rw [hx.no_suffix ind hy hu,cat_empty] at hu
    exact ⟨hu.symm,left_cancel ind (hu ▸ h)⟩
  · rw [hy.no_suffix ind hx hu,cat_empty] at hu
    exact ⟨hu,left_cancel ind (hu ▸ h)⟩

end SIT.Semantics.RingOps.Word

namespace SIT.Local
variable {m : Param.Model} {Γ : Ctx m} {w : WFun Γ}

theorem WNum.isName (h : WNum Γ w) (k : Constants Γ) :
    Pred Γ (fun x => (w x).isName) :=
  h.raw.mul k.sixteen h.scale

end SIT.Local

namespace SIT.Param
variable {Γ : Ctx} {w : WFun Γ}

theorem WNum.isName (h : WNum Γ w) :
    Pred Γ (fun m x => (w m x).isName) :=
  (h.raw.mul (Num.const Γ 16)).eq h.scale

end SIT.Param
