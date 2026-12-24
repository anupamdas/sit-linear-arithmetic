import SIT.SharpRadix
import SIT.SharpUWord

/-! # Token length and cuts of ordinary words -/
namespace SIT.Sharp
open FragBuss Semantics Words
variable {m : World}

theorem radix_jump {p : m.D} (a : m.R.Radix p) :
    ∃ j, m.h.lenOps.Jump (m.R.mulFn j (m.R.emb 4)) p := by
  let r := m.R
  obtain ⟨k,hk⟩ := pow_jump m.h a.1
  let j := m.O.msp k (r.emb 2)
  have four : m.h.lenOps.Jump (r.emb 2) (r.emb 4) := Budget.standardJump r m.h.lenOps 2
  obtain ⟨le,upper⟩ := msp_div m.h four k
  have le' : m.O.le (r.mulFn j (r.emb 4)) k := by
    rw [m.h.mul_eq]
    exact le
  have lt : r.LT k (r.mulFn (r.addFn j (r.emb 1)) (r.emb 4)) := by
    rw [m.h.mul_eq,m.h.add_eq,m.h.emb_one]
    exact upper
  have b : m.O.le k (m.h.lenOps.len p) := by rw [hk.2]; exact r.le_add_right _ _
  obtain ⟨q,hq⟩ := m.h.lenOps.jump_exists m.h.open_length (x := p) (r.trans le' b)
  have rq := jump_radix m.h hq
  obtain ⟨v,hv,ve⟩ := m.ind.split m.R rq a ((hq.index_le hk).mpr le')
  have small := (hk.lt_iff hq.shift16).mpr lt
  have ev : v = r.emb 1 := by
    apply Classical.byContradiction
    intro ne
    apply small
    rw [← ve,r.mul_comm (r.emb 16)]
    exact r.mul_le_mul_left _ (r.radix_least hv ne)
  rw [ev,r.mul_one] at ve
  exact ⟨j,ve ▸ hq⟩

theorem size_jump (w : m.R.Word) :
    m.h.lenOps.Jump (m.R.mulFn (m.h.size w) (m.R.emb 4)) w.scale := by
  obtain ⟨j,hj⟩ := radix_jump (m := m) w.radix
  rw [m.h.size_of_jump hj]
  exact hj

theorem size_bound (w : m.R.Word) : m.O.le (m.h.size w) (m.O.len w.code) :=
  m.R.trans (size_jump w).four_bound (m.h.len_mono w.scale_le_code)

theorem size_cat (a b : m.R.Word) :
    m.h.size (a ⋄ b) = m.R.addFn (m.h.size a) (m.h.size b) := by
  apply m.h.size_of_jump
  change m.h.lenOps.Jump _ (m.R.mulFn a.scale b.scale)
  rw [m.R.add_mul,m.h.add_eq,m.h.mul_eq a.scale]
  exact jump_mul m.h (size_jump a) (size_jump b)

theorem size_le (a b : m.R.Word) : m.O.le (m.h.size a) (m.h.size b) ↔ m.O.le a.scale b.scale :=
  ((m.R.mul_le _ _ (m.R.emb 4) (fun e => absurd (m.R.inj e) (by decide))).symm).trans
    ((size_jump a).index_le (size_jump b)).symm

theorem size_eq (a b : m.R.Word) : m.h.size a = m.h.size b ↔ a.scale = b.scale := by
  constructor
  · intro e
    have h := size_jump a
    rw [e] at h
    exact h.unique (size_jump b)
  · intro e
    have h := size_jump a
    rw [e] at h
    exact h.four_unique (size_jump b)

theorem size_cut (w : m.R.Word) {j : m.D} (hj : m.O.le j (m.h.size w)) :
    ∃ u v, w = u ⋄ v ∧ m.h.size u = j := by
  let r := m.R
  have b := r.mul_le_mul_right (r.emb 4) hj
  have hw := size_jump w
  have l : m.O.le (r.mulFn j (r.emb 4)) (m.O.len w.scale) := by
    change m.O.graphs.le _ (m.h.lenOps.len w.scale)
    rw [hw.2]
    exact r.trans b (r.le_add_right _ _)
  obtain ⟨q,hq⟩ := m.h.lenOps.jump_exists m.h.open_length (x := w.scale) l
  have rq := jump_radix m.h hq
  let a : r.Word := ⟨q,r.emb 0,rq,(r.pos_iff _).mpr hq.ne_zero⟩
  obtain ⟨u,v,e,eu⟩ := FragWord.Word.split_at m.ind (a := a) (c := w)
    ((hq.index_le hw).mpr b)
  exact ⟨u,v,e, (size_eq u a).mpr eu.symm |>.trans (m.h.size_of_jump (w := a) hq)⟩

theorem size_empty (m : World) : m.h.size m.stream.empty = m.R.emb 0 := by
  apply m.h.size_of_jump
  rw [m.R.zero_mul]
  exact m.h.lenOps.jump_zero

theorem size_token (m : World) (t : Tok) : m.h.size (m.R.word [t]) = m.R.emb 1 := by
  apply m.h.size_of_jump
  rw [m.R.one_mul]
  exact jump16 m.h

theorem size_word (m : World) (ts : List Tok) : m.h.size (m.R.word ts) = m.R.emb ts.length := by
  apply m.h.size_of_jump
  rw [m.R.mul_emb]
  change m.h.lenOps.Jump _ (m.R.emb (16 ^ ts.length))
  have eq : 16 ^ ts.length = 2 ^ (ts.length * 4) := by
    rw [Nat.mul_comm,Nat.pow_mul]
  rw [eq]
  exact Budget.standardJump m.R m.h.lenOps _

end SIT.Sharp
