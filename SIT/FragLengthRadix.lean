import SIT.FragLengthPower

/-!
# Indexing the original four-bit word scales

A third induction with an existential block establishes the residue of a
jump at an index divisible by four. Every scale satisfying the project's
original Radix predicate has such an index, by division with remainder.
-/
namespace SIT.FragLength.Len
open Semantics

variable {D : Type} {M : Str D} {R : RingOps M} (L : Len R)

def Rise (p j h : D) : Prop :=
  M.le h j → ∃ q, M.le q p ∧ ∃ z, M.le z p ∧ ∃ u, M.le u p ∧
    R.addFn z (R.emb 1) = q ∧ L.len z = R.mulFn h (R.emb 4) ∧
    L.len q = R.addFn (R.mulFn h (R.emb 4)) (R.emb 1) ∧ R.mulFn (R.emb 15) u = z

variable {L} {p q j k : D}

private theorem four_nz (R : RingOps M) : R.emb 4 ≠ R.emb 0 :=
  fun e => absurd (R.inj e) (by decide)

theorem Jump.shift16 (h : L.Jump (R.mulFn j (R.emb 4)) p) :
    L.Jump (R.mulFn (R.addFn j (R.emb 1)) (R.emb 4)) (R.mulFn (R.emb 16) p) := by
  have hh := h.double.double.double.double
  rw [R.add_mul,R.one_mul]
  rw [R.add_assoc,R.add_assoc,R.add_assoc,R.add_emb,R.add_emb,R.add_emb,
      ← R.mul_assoc,← R.mul_assoc,← R.mul_assoc,R.mul_emb,R.mul_emb,R.mul_emb] at hh
  exact hh

theorem rise_iff (p j h : D) : L.Rise p j h ↔
    (M.le h j → ∃ q, M.le q p ∧ L.Jump (R.mulFn h (R.emb 4)) q ∧
      ∃ u,
      R.addFn (R.mulFn (R.emb 15) u) (R.emb 1) = q) := by
  constructor
  · intro e le
    obtain ⟨q,hq,z,_,u,_,a,b,c,d⟩ := e le
    exact ⟨q,hq,⟨⟨z,a,b⟩,c⟩,u,by rw [d,a]⟩
  · intro e le
    obtain ⟨q,hq,⟨⟨z,a,b⟩,c⟩,u,d⟩ := e le
    have eq := R.add_cancel (d.trans a.symm)
    have lz : M.le z p := R.trans ((R.le_iff _ _).mpr ⟨_,a⟩) hq
    have lu : M.le u z := by
      rw [← eq]
      exact R.le_mul_of_pos_left _ ((R.lt_emb 0 15).mpr (by decide))
    exact ⟨q,hq,z,lz,u,R.trans lu lz,a,b,c,eq⟩

theorem Jump.radix (a : L.Jump (R.mulFn j (R.emb 4)) p)
    (ind : FragWord.Weak M) (ho : L.Open) (desc : ∀ p d j, Ind R (L.Descent p d j))
    (rise : Ind R (L.Rise p j)) : R.Radix p := by
  have run : L.Rise p j j := by
    apply rise
    · apply (rise_iff _ _ _).mpr
      intro _
      rw [R.zero_mul]
      refine ⟨_,(R.one_le_iff _).mpr a.ne_zero,L.jump_zero,R.emb 0,?_⟩
      rw [R.mul_zero,R.zero_add]
    intro h ih
    apply (rise_iff _ _ _).mpr
    intro le
    obtain ⟨q,_,b,u,e⟩ := (rise_iff _ _ _).mp ih (R.trans (R.le_add_right _ _) le)
    have sm := (b.shift16.index_le a).mpr (R.mul_le_mul_right _ le)
    refine ⟨_,sm,b.shift16,R.addFn q u,?_⟩
    rw [R.mul_add, R.add_assoc,e]
    have w : R.emb 16 = R.addFn (R.emb 15) (R.emb 1) := (R.add_emb 15 1).symm
    rw [w,R.add_mul,R.one_mul]
  obtain ⟨q,_,b,u,e⟩ := (rise_iff _ _ _).mp run (R.refl _)
  rw [b.unique a] at e
  exact ⟨a.pow ind ho (fun d => desc _ d _),u,e.symm.trans (R.add_comm _ _)⟩

theorem radix_index (ind : FragWord.Weak M) (ho : L.Open)
    (desc : ∀ p d j, Ind R (L.Descent p d j))
    (rise : ∀ p j, Ind R (L.Rise p j)) (a : R.Radix p) :
    ∃ j, L.Jump (R.mulFn j (R.emb 4)) p := by
  obtain ⟨k,hk⟩ := jump_of_pow ho ind desc a.1
  obtain ⟨j,r,e,lt⟩ := FragWord.division R ind k (R.emb 4) (four_nz R)
  have le : M.le (R.mulFn j (R.emb 4)) k := (R.le_iff _ _).mpr ⟨r,e⟩
  have upper : R.LT k (R.mulFn (R.addFn j (R.emb 1)) (R.emb 4)) := by
    rw [← e, R.add_mul, R.one_mul]
    exact (R.add_lt_left _ _ _).mpr lt
  have kl : M.le k (L.len p) := by rw [hk.2]; exact R.le_add_right _ _
  obtain ⟨q,hq⟩ := L.jump_exists ho (R.trans le kl)
  have hq' := hq.radix ind ho desc (rise _ _)
  obtain ⟨v,hv,ve⟩ := FragWord.radix_split R ind hq' a ((hq.index_le hk).mpr le)
  have small := (hk.lt_iff hq.shift16).mpr upper
  have ev : v = R.emb 1 := by
    apply Classical.byContradiction
    intro ne
    apply small
    rw [← ve,R.mul_comm (R.emb 16)]
    exact R.mul_le_mul_left _ (R.radix_least hv ne)
  rw [ev,R.mul_one] at ve
  exact ⟨j,ve ▸ hq⟩

theorem Jump.four_unique (h : L.Jump (R.mulFn j (R.emb 4)) p)
    (h' : L.Jump (R.mulFn k (R.emb 4)) p) : j = k :=
  R.mul_cancel (four_nz R) (R.add_cancel (h.2.symm.trans h'.2))

theorem Jump.code_len (w : R.Word) (h : L.Jump (R.mulFn j (R.emb 4)) w.scale) :
    L.len w.code = R.addFn (R.mulFn j (R.emb 4)) (R.emb 1) :=
  h.interval.mpr ⟨w.scale_le_code,by rw [R.two_mul]; exact w.code_lt_twice⟩

theorem Jump.four_bound (h : L.Jump (R.mulFn j (R.emb 4)) p) : M.le j (L.len p) := by
  rw [h.2]
  exact R.trans (R.le_mul_of_pos_right _ ((R.lt_emb 0 4).mpr (by decide))) (R.le_add_right _ _)

/-- An arbitrary number is a word code precisely when its length is 4j+1.
    The index j ranges only up to the binary length of the input. -/
theorem code_iff (ind : FragWord.Weak M) (ho : L.Open)
    (desc : ∀ p d j, Ind R (L.Descent p d j))
    (rise : ∀ p j, Ind R (L.Rise p j)) (x : D) :
    (∃ w : R.Word, w.code = x) ↔
    ∃ j, M.le j (L.len x) ∧ L.len x = R.addFn (R.mulFn j (R.emb 4)) (R.emb 1) := by
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨j,h⟩ := radix_index ind ho desc rise w.radix
    exact ⟨j,R.trans h.four_bound (L.mono w.scale_le_code),h.code_len w⟩
  · rintro ⟨j,_,e⟩
    have b : M.le (R.mulFn j (R.emb 4)) (L.len x) := by rw [e]; exact R.le_add_right _ _
    obtain ⟨q,hq⟩ := L.jump_exists ho b
    obtain ⟨le,lt⟩ := hq.interval.mp e
    obtain ⟨z,w⟩ := (R.le_iff _ _).mp le
    rw [R.two_mul,← w] at lt
    exact ⟨⟨q,z,hq.radix ind ho desc (rise _ _),(R.add_lt_left _ _ _).mp lt⟩,
      (R.add_comm z q).trans w⟩

end SIT.FragLength.Len
