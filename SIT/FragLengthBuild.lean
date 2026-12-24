import SIT.FragLengthTrace

namespace SIT.FragLengthGraph
open Semantics FragBuss FragMask
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i) (hi : 1 ≤ i)
    {x j k p q m t : D}

theorem half_lt (ne : j ≠ R.zero) : H.ring.LT (R.half j) j := by
  have h := (H.half_iff (R.half j) j).mp rfl
  by_cases z : R.half j = H.ring.emb 0
  · rw [z,H.ring.pos_iff,H.emb_zero]; exact ne
  have b := H.ring.lt_add_of_pos_right (R.half j) ((H.ring.pos_iff _).mpr z)
  rw [H.add_eq] at b
  rcases h with u|u
  · rwa [u] at b
  · have s := H.ring.le_add_right (R.add (R.half j) (R.half j)) (H.ring.emb 1)
    rw [H.add_eq,H.emb_one] at s
    exact H.ring.lt_of_lt_of_le b (Eq.mp (congrArg (R.le _) u) s)

theorem built_zero (x : D) : Built H x R.zero := by
  have h0 := H.lenOps.jump_zero
  rw [H.emb_zero] at h0
  have hz : R.le R.zero (R.len x) := by rw [← H.emb_zero]; exact H.ring.least _
  obtain ⟨p,lp,hp,_⟩ := H.bit_power hz
  rw [hp.unique h0] at lp
  have lt : H.ring.LT (H.ring.emb 1) (H.ring.mulFn (H.ring.emb 2) (H.ring.emb 1)) := by
    rw [H.ring.mul_one,H.ring.lt_iff,H.ring.add_emb]; exact H.ring.refl _
  have b := (bit_small H h0 lt).mpr (H.ring.refl _)
  have t : H.ring.LT (H.ring.emb 0) (H.ring.mulFn (H.ring.emb 1) (H.ring.emb 1)) := by
    rw [H.ring.mul_one]; exact H.ring.one_pos
  refine ⟨_,lp,h0,_,H.ring.le_of_lt lt,lt,b,_,H.ring.le_of_lt t,t,?_⟩
  intro k _ bk
  have l := bit_length H bk
  rw [← H.len_eq,h0.2,H.ring.lt_succ_iff,← H.emb_zero,H.ring.le_zero_iff] at l
  subst k
  rw [H.emb_zero]
  refine ⟨⟨_,H.ring.refl _,h0,H.ring.emb 0,H.ring.emb 0,?_,H.ring.one_pos,?_⟩,Or.inl rfl⟩
  · rw [H.ring.mul_one,H.ring.mul_one,H.ring.add_zero,H.ring.zero_add]
  · rw [← H.emb_zero]; exact H.ring.one_pos

include hi
theorem append (hp : H.lenOps.Jump j p) (b : R.le p (FragCount.cap R x))
    (ne : j ≠ R.zero) (earlier : Built H x (R.half j)) : Built H x j := by
  obtain ⟨q,_,hq,m,_,lm,bm,t,_,lt,good⟩ := earlier
  have sq : R.le (H.ring.mulFn q q) p := by
    rcases link_iff H hi hp hq rfl with ⟨e,_⟩|⟨e,_⟩
    · rw [e]; exact H.ring.refl _
    · rw [e,H.ring.two_mul]; exact H.ring.le_add_right _ _
  have lq := (hq.double.index_le hp).mpr (H.ring.discrete (half_lt H ne))
  have sm := H.ring.lt_of_lt_of_le lm lq
  have st := H.ring.lt_of_lt_of_le lt sq
  have lj := H.len_le hi p
  rw [← H.len_eq,hp.2] at lj
  have lj := (H.ring.lt_iff _ _).mpr lj
  have l' : H.ring.LT (H.ring.addFn m p) (H.ring.mulFn (H.ring.emb 2) p) := by
    rw [H.ring.two_mul,H.ring.add_lt]; exact sm
  have t' : H.ring.LT (H.ring.addFn (H.ring.mulFn j p) t) (H.ring.mulFn p p) := by
    have l := H.ring.mul_le_mul_right p (H.ring.discrete lj)
    rw [H.ring.add_mul,H.ring.one_mul] at l
    exact H.ring.lt_of_lt_of_le ((H.ring.add_lt_left _ _ _).mpr st) l
  refine ⟨_,b,hp,_,H.ring.le_of_lt l',l',bit_new H hp sm,
    _,H.ring.le_of_lt t',t',?_⟩
  intro k _ bk
  have kj : R.le k j := (H.ring.lt_succ_iff _ _).mp
    (H.ring.lt_of_lt_of_le (bit_length H bk) ((hp.double.boundary _).mp l'))
  rcases H.ring.lt_or_eq_of_le kj with l|rfl
  · have old := (bit_keep H hi hp l m).mp bk
    obtain ⟨⟨u,lu,hu,f⟩,r⟩ := good k (H.ring.le_of_lt (bit_length H old)) old
    have uq : R.le u q := by
      apply (hu.index_le hq).mpr
      apply (H.ring.lt_succ_iff _ _).mp
      exact H.ring.lt_of_lt_of_le (bit_length H old) ((hq.double.boundary _).mp lm)
    have us := H.ring.trans (H.ring.mul_le_mul uq uq) sq
    refine ⟨⟨u,H.ring.trans lu (H.ring.le_add_right _ _),hu,
      f.keep hi (H.jump_pow hi hu) (H.jump_pow hi hp) us j⟩,?_⟩
    rcases r with e|⟨v,lv,vk,hv,h⟩
    · exact Or.inl e
    · exact Or.inr ⟨v,H.ring.trans lv (H.len_mono (H.ring.le_add_right _ _)),vk,
        (bit_keep H hi hp (H.ring.lt_trans vk l) m).mpr hv,h⟩
  · have h := half_lt H ne
    refine ⟨⟨p,H.ring.le_add_left _ _,hp,H.ring.emb 0,t,?_,st,lj⟩,
      Or.inr ⟨_,H.ring.trans (H.ring.le_of_lt h)
        (H.ring.le_of_lt (bit_length H bk)),h,(bit_keep H hi hp h m).mpr bm,rfl⟩⟩
    rw [H.ring.zero_mul,H.ring.zero_add]

end SIT.FragLengthGraph
