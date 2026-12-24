import SIT.FragWordSearch
import SIT.FragWordStandard
import SIT.NameDigits

/-!
# Binary decomposition of unary names with bounded existential induction

All predicates (`isName`, `digitName`) and arithmetic words are the originals.
The only search needed for a binary parent is the greatest radix whose
square is below the given input. Its explicit formula is in FragWordSearch.
-/
namespace SIT.FragWord
open Semantics RingOps
variable {D : Type} {M : Str D} (R : RingOps M)

section
variable (ind : Laws M)

theorem clean_of_raw_zero {w : R.Word} (hz : w.raw = R.emb 0) :
    (FragWord.stream R ind).clean w := by
  rintro ⟨u, v, rfl⟩
  have h : R.addFn u.raw (R.mulFn u.scale (R.emb 13)) = R.emb 0 :=
    ((R.add_eq_zero _ _).mp hz).1
  have he := ((R.add_eq_zero _ _).mp h).2
  exact R.mul_ne_zero u.scale_ne (fun h => absurd (R.inj h) (by decide)) he

def longVar (p : R.Word) : R.Word :=
  (FragWord.stream R ind).cat (R.ticks p) (R.word [.v])

theorem longVar_clean (p : R.Word) :
    (FragWord.stream R ind).clean (FragWord.longVar R ind p) :=
  (FragWord.stream R ind).clean_cat (FragWord.clean_of_raw_zero R ind (w := R.ticks p) rfl)
    (FragWord.token_clean R ind (by decide))

theorem longVar_code (p : R.Word) :
    (FragWord.longVar R ind p).code = R.mulFn p.scale (R.emb 17) := by
  unfold longVar
  rw [show (FragWord.stream R ind).cat = Word.cat ind from rfl, Word.cat_code, R.word_code]
  exact R.zero_add _

theorem longVar_gt (p : R.Word) : R.LT p.code (FragWord.longVar R ind p).code := by
  rw [FragWord.longVar_code R ind]
  have h := R.mul_le_mul_left p.scale ((R.le 2 17).mpr (by decide))
  rw [R.mul_two] at h
  exact R.lt_of_lt_of_le p.code_lt_twice h

theorem longVar_standard (ts : List Words.Tok) :
    FragWord.longVar R ind (R.word ts) = R.word (Words.varWord ts.length) := by
  apply Word.code_inj ind
  rw [FragWord.longVar_code R ind, R.word_scale, R.mul_emb, R.word_code, StringArithmetic.pack_varWord,
    Nat.mul_comm]
  rfl

namespace Word
variable {R : RingOps M}
variable {x y z u : R.Word} {b c : Bool}

theorem longVar_raw (p : R.Word) : (FragWord.longVar R ind p).raw = p.scale := by
  change R.addFn (R.emb 0) (R.mulFn p.scale (R.emb 1)) = p.scale
  rw [R.zero_add, R.mul_one]

theorem longVar_name (p : R.Word) : (FragWord.longVar R ind p).isName := by
  rw [RingOps.Word.isName, longVar_raw]
  rfl

include ind in
theorem isName.radix_raw {w : R.Word} (h : w.isName) : R.Radix w.raw := by
  have hs : R.Radix (R.emb 16) := (R.word [.v]).radix
  obtain ⟨q,hq,eq⟩ := ind.split R hs w.radix h.scale_bound
  have he : w.raw = q := R.mul_cancel hs.1.1
    ((show R.mulFn w.raw (R.emb 16) = w.scale from h).trans
      (eq.symm.trans (R.mul_comm _ _)))
  exact he.symm ▸ hq

theorem name_iff (w : R.Word) : w.isName ↔ ∃ p : R.Word, w = FragWord.longVar R ind p := by
  constructor
  · intro h
    let p : R.Word := ⟨w.raw,R.emb 0,isName.radix_raw ind h,(R.pos_iff _).mpr h.ne_zero⟩
    refine ⟨p,RingOps.Word.ext (show R.mulFn w.raw (R.emb 16) = w.scale from h).symm ?_⟩
    exact (longVar_raw ind p).symm
  · rintro ⟨p,rfl⟩
    exact longVar_name ind p

theorem isName.clean {w : R.Word} (h : w.isName) : (FragWord.stream R ind).clean w := by
  obtain ⟨p,rfl⟩ := (name_iff ind w).mp h
  exact FragWord.longVar_clean R ind p

include ind in
theorem var_name (R : RingOps M) (i : Nat) : (R.word (Words.varWord i)).isName := by
  let ts := List.replicate i Words.Tok.tick
  have h := longVar_name ind (R.word ts)
  rw [FragWord.longVar_standard R ind, show ts.length = i from List.length_replicate ..] at h
  exact h

include ind in
theorem name_anchor {w : R.Word} {n : Nat} (h : w.code = R.emb n) :
    w.isName ↔ StringArithmetic.IsVar n := by
  rw [StringArithmetic.isVar_iff]
  constructor
  · intro hn
    obtain ⟨p,rfl⟩ := (name_iff ind w).mp hn
    have ub := R.trans p.scale_le_code (R.le_of_lt (FragWord.longVar_gt R ind p))
    rw [h] at ub
    obtain ⟨k,_,hk⟩ := R.small _ _ ub
    have hp := p.radix
    rw [hk,R.radix_standard,StringArithmetic.pow16_iff] at hp
    obtain ⟨i,rfl⟩ := hp
    rw [FragWord.longVar_code R ind,hk,R.mul_emb] at h
    exact ⟨i,by rw [StringArithmetic.pack_varWord, Nat.mul_comm]; exact (R.inj h).symm⟩
  · rintro ⟨i,rfl⟩
    have e := code_inj ind (h.trans (R.word_code _).symm)
    exact e.symm ▸ var_name ind R i

theorem isName.no_suffix {x y t : R.Word} (hx : x.isName) (hy : y.isName)
    (eq : y = cat ind x t) : t = RingOps.Word.empty R := by
  apply Classical.byContradiction
  intro nt
  obtain ⟨p, hp⟩ := (name_iff ind y).mp hy
  have hl : M.le x.scale (R.ticks p).scale := by
    apply (R.mul_le _ _ _ (show R.emb 16 ≠ R.emb 0 from (R.word [.v]).scale_ne)).mp
    have he : R.mulFn x.scale t.scale = R.mulFn (R.ticks p).scale (R.emb 16) :=
      congrArg RingOps.Word.scale (eq.symm.trans hp)
    rw [← he]
    exact R.mul_le_mul_left _ (R.radix_least t.radix (fun e => nt ((RingOps.Word.eq_empty _).mpr e)))
  obtain ⟨u,hu,_⟩ := compare_le ind (a := x) (c := R.ticks p)
    (d := R.word [.v]) (eq.symm.trans hp) hl
  have hr : R.addFn x.raw (R.mulFn x.scale u.raw) = R.emb 0 := congrArg RingOps.Word.raw hu.symm
  exact hx.ne_zero ((R.add_eq_zero _ _).mp hr).1

/-- No legal variable name is a proper prefix of another. -/
theorem name_prefix {x a y b : R.Word} (hx : x.isName) (hy : y.isName)
    (h : cat ind x a = cat ind y b) : x = y ∧ a = b := by
  rcases compare ind h with ⟨u,hu,he⟩ | ⟨u,hu,he⟩
  · rw [isName.no_suffix ind hx hy hu,cat_empty] at hu
    exact ⟨hu.symm,left_cancel ind (hu ▸ h)⟩
  · rw [isName.no_suffix ind hy hx hu,cat_empty] at hu
    exact ⟨hu,left_cancel ind (hu ▸ h)⟩

def mkName (r : D) (hr : R.Radix r) : R.Word :=
  ⟨R.mulFn r (R.emb 16), r, ind.mul R hr (R.word [.v]).radix, by
    have h := (R.mul_lt_left _ _ r hr.1.1).mpr ((R.lt_emb 1 16).mpr (by decide))
    rwa [R.mul_one] at h⟩

theorem mkName_name (r : D) (hr : R.Radix r) : (mkName ind r hr).isName := rfl

include ind in
theorem isName.factor_radix (hx : x.isName) (b : Bool) : R.Radix (x.nameFactor b) := by
  cases b
  · exact isName.radix_raw ind hx
  · exact x.radix

include ind in
theorem digitName.total (hx : x.isName) (b : Bool) :
    ∃ z, RingOps.Word.digitName b x z :=
  ⟨mkName ind _ (ind.mul R (isName.radix_raw ind hx) (isName.factor_radix ind hx b)),hx,rfl,rfl⟩

include ind in
theorem var_raw (R : RingOps M) (i : Nat) :
    (R.word (Words.varWord i)).raw = R.emb (16 ^ i) := by
  have h := longVar_raw ind (R.word (List.replicate i Words.Tok.tick))
  rw [FragWord.longVar_standard R ind, R.word_scale, Header.scale, List.length_replicate] at h
  exact h

include ind in
theorem digitName.standard (R : RingOps M) (b : Bool) (i : Nat) :
    RingOps.Word.digitName b (R.word (Words.varWord i)) (R.word (Words.varWord (2*i+b.toNat))) := by
  have hx := var_name ind R i
  refine ⟨hx,var_name ind R _,?_⟩
  unfold RingOps.Word.isName at hx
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
  obtain ⟨q,hq,e⟩ := ind.split R (isName.radix_raw ind hx) (isName.radix_raw ind hy) (R.le_of_lt h)
  have ne : q ≠ R.emb 1 := by
    intro he
    rw [he,R.mul_one] at e
    exact R.ne_of_lt h e
  unfold RingOps.Word.isName at hx
  rw [← hx,← e]
  exact R.mul_le_mul_left _ (R.radix_least hq ne)

include ind in
theorem digitName.strict (h : RingOps.Word.digitName b x z) (k : RingOps.Word.digitName c y u)
    (hlt : R.LT x.raw y.raw) : R.LT z.raw u.raw := by
  rw [← h.2.2,← k.2.2]
  exact R.lt_of_lt_of_le ((R.mul_lt _ _ _ (isName.factor_radix ind h.1 b).1.1).mpr hlt)
    (R.mul_le_mul_left _ (R.trans (x.nameFactor_le_scale b)
      (R.trans (isName.gap ind h.1 k.1 hlt) (y.raw_le_nameFactor c))))

include ind in
theorem digitName.injective (h : RingOps.Word.digitName b x z) (k : RingOps.Word.digitName c y z) : x = y ∧ b = c := by
  have e := h.1.raw_ext k.1 (R.antisymm
    (R.le_of_not_lt (fun ht => R.lt_irrefl _ (digitName.strict ind k h ht)))
    (R.le_of_not_lt (fun ht => R.lt_irrefl _ (digitName.strict ind h k ht))))
  subst y
  refine ⟨rfl,?_⟩
  have eq := R.mul_left_cancel h.1.ne_zero (h.2.2.trans k.2.2.symm)
  cases b <;> cases c
  · rfl
  · exact False.elim (R.ne_of_lt x.small eq)
  · exact False.elim (R.ne_of_lt x.small eq.symm)
  · rfl

include ind in
theorem digitName.parent_lt (h : RingOps.Word.digitName b x z) (ne : z ≠ R.word [.v]) :
    R.LT x.code z.code := by
  have hn : x.nameFactor b ≠ R.emb 1 := by
    intro he
    have hr := R.trans (x.raw_le_nameFactor b) (show M.le _ (R.emb 1) from he ▸ R.refl _)
    have eq := R.antisymm hr ((R.one_le_iff _).mpr h.1.ne_zero)
    apply ne
    exact h.2.1.raw_ext (var_name ind R 0) (by rw [← h.2.2,he,R.mul_one,eq];rfl)
  have ht := R.lt_of_le_of_ne ((R.one_le_iff _).mpr (isName.factor_radix ind h.1 b).1.1) (Ne.symm hn)
  have hp := (R.mul_lt_left _ _ x.code ((R.pos_iff _).mp x.code_pos)).mpr ht
  rwa [R.mul_one,← h.code] at hp

end Word

end

variable (ind : Weak M)

include ind in
/-- Halving the number of printed symbols, directly for a radix scale. -/
theorem radix_half {t : D} (ht : R.Radix t) :
    ∃ q, R.Radix q ∧
      (R.mulFn q q = t ∨ R.mulFn q (R.mulFn q (R.emb 16)) = t) := by
  obtain ⟨q,⟨hq,hle⟩,hmax⟩ := maximal_root R ind ht
  obtain ⟨s,hs,e⟩ := FragWord.radix_split R ind (FragWord.radix_mul R ind hq hq) ht hle
  have hsmall : R.LT s (R.emb 256) := by
    intro hg
    have hsq := R.mul_le_mul_left (R.mulFn q q) hg
    rw [← R.radix_next_sq,e] at hsq
    let y := Word.mkName ind q hq
    exact y.small (hmax _ ⟨y.radix,hsq⟩)
  refine ⟨q,hq,?_⟩
  rcases radix_bit hs hsmall with rfl | rfl
  · rw [R.mul_one] at e
    exact Or.inl e
  · rw [R.mul_assoc] at e
    exact Or.inr e

include ind in
theorem Word.isName.parent {R : RingOps M} {w : R.Word} (hw : w.isName) :
    ∃ x b, RingOps.Word.digitName b x w := by
  obtain ⟨q,hq,h⟩ := FragWord.radix_half R ind (Word.isName.radix_raw ind hw)
  let x := Word.mkName ind q hq
  rcases h with e | e
  · exact ⟨x,false,rfl,hw,e⟩
  · exact ⟨x,true,rfl,hw,e⟩

end SIT.FragWord
