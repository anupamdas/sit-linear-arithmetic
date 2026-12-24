import SIT.FragLengthDef
import SIT.FragDefFun
import SIT.FragWordStandard

/-!
# The token length of a model word is a term

Applying half twice discards the sentinel and converts the binary
length to the number of four-bit tokens. Comparisons and cuts in the old
scale representation now use sharply bounded positions.
-/
namespace SIT.FragBuss.Ops.Models
open Semantics
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)

noncomputable def size (w : H.ring.Word) := R.half (R.half (R.len w.code))

theorem size_of_jump {w : H.ring.Word} {j : D}
    (hj : H.lenOps.Jump (H.ring.mulFn j (H.ring.emb 4)) w.scale) : H.size w = j := by
  have e : R.len w.code = R.succ (R.add (R.add j j) (R.add j j)) := by
    have h := hj.code_len w
    have e4 : H.ring.emb 4 = H.ring.addFn (H.ring.emb 2) (H.ring.emb 2) :=
      (H.ring.add_emb 2 2).symm
    rw [e4,H.ring.mul_add,H.ring.mul_two,H.add_eq,H.add_eq,H.add_eq,H.emb_one] at h
    exact h
  have a := (H.half_iff (R.add j j) (R.len w.code)).mpr (Or.inr e.symm)
  have b := (H.half_iff j (R.add j j)).mpr (Or.inl rfl)
  rw [size,← a,← b]

variable (hi : 1 ≤ i)
include hi

theorem size_jump (w : H.ring.Word) :
    H.lenOps.Jump (H.ring.mulFn (H.size w) (H.ring.emb 4)) w.scale := by
  obtain ⟨j,hj⟩ := (H.radix_iff hi w.scale).mp w.radix
  rw [← H.mul_eq] at hj
  rw [H.size_of_jump hj]
  exact hj

theorem size_bound (w : H.ring.Word) : R.le (H.size w) (R.len w.code) :=
  H.ring.trans (H.size_jump hi w).four_bound (H.len_mono w.scale_le_code)

theorem size_cat (a b : H.ring.Word) :
    H.size ((FragWord.stream H.ring (H.ind.weak hi)).cat a b) =
      H.ring.addFn (H.size a) (H.size b) := by
  apply H.size_of_jump
  change H.lenOps.Jump _ (H.ring.mulFn a.scale b.scale)
  rw [H.ring.add_mul,H.add_eq,H.mul_eq a.scale]
  exact H.jump_mul hi (H.size_jump hi a) (H.size_jump hi b)

theorem size_le (a b : H.ring.Word) : R.le (H.size a) (H.size b) ↔ R.le a.scale b.scale :=
  ((H.ring.mul_le _ _ (H.ring.emb 4) (fun e => absurd (H.ring.inj e) (by decide))).symm).trans
    ((H.size_jump hi a).index_le (H.size_jump hi b)).symm

theorem size_eq (a b : H.ring.Word) : H.size a = H.size b ↔ a.scale = b.scale := by
  constructor
  · intro e
    have h := H.size_jump hi a
    rw [e] at h
    exact h.unique (H.size_jump hi b)
  · intro e
    have h := H.size_jump hi a
    rw [e] at h
    exact h.four_unique (H.size_jump hi b)

theorem size_cut (w : H.ring.Word) {j : D} (hj : R.le j (H.size w)) :
    ∃ u v, w = FragWord.Word.cat (H.ind.weak hi) u v ∧ H.size u = j := by
  have b := H.ring.mul_le_mul_right (H.ring.emb 4) hj
  have hw := H.size_jump hi w
  have l : R.le (H.ring.mulFn j (H.ring.emb 4)) (R.len w.scale) := by
    change R.graphs.le _ (H.lenOps.len w.scale)
    rw [hw.2]
    exact H.ring.trans b (H.ring.le_add_right _ _)
  obtain ⟨q,hq⟩ := H.lenOps.jump_exists H.open_length (x := w.scale) l
  have rq := hq.radix (H.ind.weak hi) H.open_length (H.descent_ind hi) (H.rise_ind hi _ _)
  let a : H.ring.Word := ⟨q,H.ring.emb 0,rq,(H.ring.pos_iff _).mpr hq.ne_zero⟩
  obtain ⟨u,v,e,eu⟩ := FragWord.Word.split_at (H.ind.weak hi) (a := a) (c := w)
    ((hq.index_le hw).mpr b)
  exact ⟨u,v,e, (H.size_eq hi u a).mpr eu.symm |>.trans (H.size_of_jump (w := a) hq)⟩

end SIT.FragBuss.Ops.Models

namespace SIT.FragDef
open FragBuss
variable {D : Type} {R : Ops D} {i : Nat} {H : R.Models i} {Γ : Ctx D} {w : WFn H Γ}

theorem WNum.size (hw : WNum H Γ w) : Num R Γ (fun x => H.size (w x)) := hw.code.len.half.half

end SIT.FragDef
