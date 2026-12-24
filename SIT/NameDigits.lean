import SIT.UniformName
import SIT.LocalFrame

/-!
# Binary construction of unary variable names

For payload r the two children have payloads r² and 16r². These are
ordinary unary names. The square operations are total, and every name
has a unique binary parent and digit. Existence of the parent in an
arbitrary model uses a greatest witness for a bounded formula.
-/

namespace SIT.Semantics.RingOps.Word

variable {D : Type} {M : Str D} {R : RingOps M}
variable {x y z u : R.Word} {b c : Bool}

theorem isName.raw_ext (hx : x.isName) (hy : y.isName) (e : x.raw = y.raw) : x = y := by
  unfold isName at hx hy
  exact ext (by rw [← hx, ← hy, e]) e

theorem isName.code_raw (hx : x.isName) : x.code = R.mulFn x.raw (R.emb 17) := by
  unfold isName at hx
  rw [code, ← hx]
  have h : R.emb 17 = R.addFn (R.emb 1) (R.emb 16) := (R.add_emb 1 16).symm
  rw [h, R.mul_add, R.mul_one]

def nameFactor (x : R.Word) (b : Bool) : D := if b then x.scale else x.raw

def digitName (b : Bool) (x z : R.Word) : Prop :=
  x.isName ∧ z.isName ∧ R.mulFn x.raw (x.nameFactor b) = z.raw

theorem digitName.unique (h : digitName b x z) (k : digitName b x u) : z = u :=
  h.2.1.raw_ext k.2.1 (h.2.2.symm.trans k.2.2)

theorem raw_le_nameFactor (x : R.Word) (b : Bool) : M.le x.raw (x.nameFactor b) := by
  cases b
  · exact R.refl _
  · exact R.le_of_lt x.small

theorem nameFactor_le_scale (x : R.Word) (b : Bool) : M.le (x.nameFactor b) x.scale := by
  cases b
  · exact R.le_of_lt x.small
  · exact R.refl _

theorem digitName.code (h : digitName b x z) :
    z.code = R.mulFn x.code (x.nameFactor b) := by
  rw [h.2.1.code_raw, ← h.2.2, h.1.code_raw, R.mul_assoc, R.mul_comm (x.nameFactor b),
    ← R.mul_assoc]

theorem digitName.code_le_sq (h : digitName b x z) : M.le z.code (R.mulFn x.code x.code) := by
  rw [h.code]
  exact R.mul_le_mul_left _ (R.trans (nameFactor_le_scale x b) x.scale_le_code)

variable (ind : M.Induction)

def mkName (r : D) (hr : R.Radix r) : R.Word :=
  ⟨R.mulFn r (R.emb 16), r, R.radix_mul ind hr (R.word [.v]).radix, by
    have h := (R.mul_lt_left _ _ r hr.1.1).mpr ((R.lt_emb 1 16).mpr (by decide))
    rwa [R.mul_one] at h⟩

theorem mkName_name (r : D) (hr : R.Radix r) : (mkName ind r hr).isName := rfl

include ind in
theorem isName.factor_radix (hx : x.isName) (b : Bool) : R.Radix (x.nameFactor b) := by
  cases b
  · exact hx.radix_raw ind
  · exact x.radix

include ind in
theorem digitName.total (hx : x.isName) (b : Bool) :
    ∃ z, digitName b x z :=
  ⟨mkName ind _ (R.radix_mul ind (hx.radix_raw ind) (hx.factor_radix ind b)),hx,rfl,rfl⟩

include ind in
theorem var_raw (R : RingOps M) (i : Nat) :
    (R.word (Words.varWord i)).raw = R.emb (16 ^ i) := by
  have h := longVar_raw ind (R.word (List.replicate i Words.Tok.tick))
  rw [R.longVar_standard, R.word_scale, Header.scale, List.length_replicate] at h
  exact h

include ind in
theorem digitName.standard (R : RingOps M) (b : Bool) (i : Nat) :
    digitName b (R.word (Words.varWord i)) (R.word (Words.varWord (2*i+b.toNat))) := by
  have hx := var_name ind R i
  refine ⟨hx,var_name ind R _,?_⟩
  unfold isName at hx
  cases b
  · change R.mulFn _ (R.word (Words.varWord i)).raw = _
    rw [var_raw ind,var_raw ind,R.mul_emb,Nat.two_mul,Nat.pow_add,Nat.pow_add,Bool.toNat_false,Nat.pow_zero,Nat.mul_one]
  · change R.mulFn _ (R.word (Words.varWord i)).scale = _
    rw [← hx,var_raw ind,var_raw ind,R.mul_emb,R.mul_emb,Nat.two_mul,Nat.pow_add,
      Nat.pow_add,Nat.mul_assoc]
    rfl

include ind in
theorem isName.gap (hx : x.isName) (hy : y.isName) (h : R.LT x.raw y.raw) :
    M.le x.scale y.raw := by
  obtain ⟨q,hq,e⟩ := R.radix_split ind (hx.radix_raw ind) (hy.radix_raw ind) (R.le_of_lt h)
  have ne : q ≠ R.emb 1 := by
    intro he
    rw [he,R.mul_one] at e
    exact R.ne_of_lt h e
  unfold isName at hx
  rw [← hx,← e]
  exact R.mul_le_mul_left _ (R.radix_least hq ne)

include ind in
theorem digitName.strict (h : digitName b x z) (k : digitName c y u)
    (hlt : R.LT x.raw y.raw) : R.LT z.raw u.raw := by
  rw [← h.2.2,← k.2.2]
  exact R.lt_of_lt_of_le ((R.mul_lt _ _ _ (h.1.factor_radix ind b).1.1).mpr hlt)
    (R.mul_le_mul_left _ (R.trans (x.nameFactor_le_scale b)
      (R.trans (h.1.gap ind k.1 hlt) (y.raw_le_nameFactor c))))

include ind in
theorem digitName.injective (h : digitName b x z) (k : digitName c y z) : x = y ∧ b = c := by
  have e := h.1.raw_ext k.1 (R.antisymm
    (R.le_of_not_lt (fun ht => R.lt_irrefl _ (k.strict ind h ht)))
    (R.le_of_not_lt (fun ht => R.lt_irrefl _ (h.strict ind k ht))))
  subst y
  refine ⟨rfl,?_⟩
  have eq := R.mul_left_cancel h.1.ne_zero (h.2.2.trans k.2.2.symm)
  cases b <;> cases c
  · rfl
  · exact False.elim (R.ne_of_lt x.small eq)
  · exact False.elim (R.ne_of_lt x.small eq.symm)
  · rfl

include ind in
theorem digitName.parent_lt (h : digitName b x z) (ne : z ≠ R.word [.v]) :
    R.LT x.code z.code := by
  have hn : x.nameFactor b ≠ R.emb 1 := by
    intro he
    have hr := R.trans (x.raw_le_nameFactor b) (show M.le _ (R.emb 1) from he ▸ R.refl _)
    have eq := R.antisymm hr ((R.one_le_iff _).mpr h.1.ne_zero)
    apply ne
    exact h.2.1.raw_ext (var_name ind R 0) (by rw [← h.2.2,he,R.mul_one,eq];rfl)
  have ht := R.lt_of_le_of_ne ((R.one_le_iff _).mpr (h.1.factor_radix ind b).1.1) (Ne.symm hn)
  have hp := (R.mul_lt_left _ _ x.code ((R.pos_iff _).mp x.code_pos)).mpr ht
  rwa [R.mul_one,← h.code] at hp

end SIT.Semantics.RingOps.Word

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D} {R : RingOps M}

/-- A radix strictly below 256 can only supply zero or one extra tick. -/
theorem radix_bit {s : D} (hs : R.Radix s) (h : R.LT s (R.emb 256)) :
    s = R.emb 1 ∨ s = R.emb 16 := by
  obtain ⟨n,_,e⟩ := R.small _ _ (R.le_of_lt h)
  rw [e,R.radix_standard,StringArithmetic.pow16_iff] at hs
  obtain ⟨i,rfl⟩ := hs
  rw [e,R.lt_emb] at h
  have hi : i < 2 := Nat.lt_of_not_ge (fun hg =>
    Nat.not_le_of_lt h (Nat.pow_le_pow_right (show 0 < 16 by decide) hg))
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact Or.inl e
  · exact Or.inr e

theorem radix_next_sq (R : RingOps M) (q : D) :
    R.mulFn (R.mulFn q (R.emb 16)) (R.mulFn q (R.emb 16)) =
    R.mulFn (R.mulFn q q) (R.emb 256) := by
  have e : R.emb 256 = R.mulFn (R.emb 16) (R.emb 16) := (R.mul_emb 16 16).symm
  rw [e,R.mul_assoc,R.mul_comm (R.emb 16) (R.mulFn q _),R.mul_assoc q,
    R.mul_assoc q]

variable (m : Param.Model)

/-- Maximize the radix q with q² at most w.raw. The only induction
in this search is the model's bounded induction for a relational formula. -/
theorem radix_half (w : m.R.Word) (hw : w.isName) :
    ∃ q, m.R.Radix q ∧
      (m.R.mulFn q q = w.raw ∨ m.R.mulFn q (m.R.mulFn q (m.R.emb 16)) = w.raw) := by
  let P (q : m.D) := m.R.Radix q ∧ ∃ t, m.M.le t w.raw ∧ m.R.mulFn q q = t
  have hp : Local.Pred (Local.frame m w w) P := by
    have ix := Local.frame.index m w w
    refine (ix.radix (Local.frame.const m w w)).and ?_
    apply Local.Pred.bex (Local.frame.first m w w).raw
    intro Δ r e u hu
    exact (ix.lift e).mul (ix.lift e) hu
  have ex : ∃ q, P q :=
    ⟨m.R.emb 1,m.R.radix_one,_,(m.R.one_le_iff _).mpr hw.ne_zero,m.R.one_mul _⟩
  have bound : ∀ q, P q → m.M.le q w.raw := by
    rintro q ⟨hq,t,ht,rfl⟩
    exact m.R.trans (m.R.le_mul_of_pos_right _ ((m.R.pos_iff _).mpr hq.1.1)) ht
  obtain ⟨q,⟨hq,t,hle,rfl⟩,hmax⟩ := Local.frame.greatest hp ex w.raw bound
  obtain ⟨s,hs,e⟩ := m.R.radix_split m.ind (m.R.radix_mul m.ind hq hq)
    (hw.radix_raw m.ind) hle
  have hsmall : m.R.LT s (m.R.emb 256) := by
    intro hg
    have hsq := m.R.mul_le_mul_left (m.R.mulFn q q) hg
    rw [← m.R.radix_next_sq,e] at hsq
    let y := Word.mkName m.ind q hq
    exact y.small (hmax _ ⟨y.radix,_,hsq,rfl⟩)
  refine ⟨q,hq,?_⟩
  rcases radix_bit hs hsmall with rfl | rfl
  · rw [m.R.mul_one] at e
    exact Or.inl e
  · rw [m.R.mul_assoc] at e
    exact Or.inr e

/-- The binary predecessor exists even at nonstandard scales. -/
theorem Word.isName.parent {w : m.R.Word} (hw : w.isName) :
    ∃ x b, Word.digitName b x w := by
  obtain ⟨q,hq,h⟩ := radix_half m w hw
  let x := Word.mkName m.ind q hq
  rcases h with e | e
  · exact ⟨x,false,rfl,hw,e⟩
  · exact ⟨x,true,rfl,hw,e⟩

end SIT.Semantics.RingOps

namespace SIT.Local
variable {m : Param.Model} {Γ : Ctx m} {x z : WFun Γ}

theorem WNum.digitName (hx : WNum Γ x) (hz : WNum Γ z) (k : Constants Γ) (b : Bool) :
    Pred Γ (fun i => Semantics.RingOps.Word.digitName b (x i) (z i)) := by
  refine (hx.isName k).and ((hz.isName k).and ?_)
  cases b
  · exact hx.raw.mul hx.raw hz.raw
  · exact hx.raw.mul hx.scale hz.raw

end SIT.Local

namespace SIT.UniformB
open Param (Ctx WFun)
variable {Γ : Ctx} {x z : WFun Γ}

theorem WNum.digitName (hx : WNum Γ x) (hz : WNum Γ z) (k : Constants Γ) (b : Bool) :
    Pred Γ (fun m i => Semantics.RingOps.Word.digitName b (x m i) (z m i)) := by
  refine (hx.isName k).and ((hz.isName k).and ?_)
  cases b
  · exact hx.raw.mul hx.raw hz.raw
  · exact hx.raw.mul hx.scale hz.raw

end SIT.UniformB

namespace SIT.Param
variable {Γ : Ctx} {x z : WFun Γ}

theorem WNum.digitName (hx : WNum Γ x) (hz : WNum Γ z) (b : Bool) :
    Pred Γ (fun m i => Semantics.RingOps.Word.digitName b (x m i) (z m i)) := by
  refine hx.isName.and (hz.isName.and ?_)
  cases b
  · exact (hx.raw.mul hx.raw).eq hz.raw
  · exact (hx.raw.mul hx.scale).eq hz.raw

end SIT.Param
