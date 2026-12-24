import SIT.FragMask

/-!
# A packed table for bounded counters

There is one field per input step, of binary width |n|. Only tables
of (d+1)|n| bits, for d steps, will be used. In the two applications
d is at most |n| or d is the number of complete |n|-sized blocks.
-/
namespace SIT.FragCount
open Semantics FragBuss
variable {D : Type} {R : Ops D} {i : Nat} (H : R.Models i)
    {C n t k a b j p z : D}

noncomputable def slot (n k : D) := H.ring.mulFn k (R.len n)

abbrev cap (R : Ops D) (C : D) := R.succ (R.add C C)

def Fetch (C n t k a : D) : Prop :=
  ∃ p, H.lenOps.Jump (R.len n) p ∧
  ∃ z, R.le z (cap R C) ∧ H.lenOps.Jump (slot H n k) z ∧
  ∃ q r, H.ring.addFn (H.ring.mulFn (H.ring.addFn (H.ring.mulFn q p) a) z) r = t ∧
    H.ring.LT r z ∧ H.ring.LT a p

theorem next_slot (n k : D) :
    slot H n (R.succ k) = H.ring.addFn (slot H n k) (R.len n) := by
  unfold slot
  have e : R.succ k = H.ring.addFn k (H.ring.emb 1) := by
    rw [H.add_eq,H.emb_one]; rfl
  rw [e,H.ring.add_mul,H.ring.one_mul]

theorem zero_slot (n : D) : slot H n R.zero = R.zero := by
  unfold slot
  rw [← H.emb_zero,H.ring.zero_mul]

variable {H}
theorem Fetch.unique (u : Fetch H C n t k a) (v : Fetch H C n t k b) : a = b := by
  obtain ⟨p,hp,z,_,hz,q,r,e,l,la⟩ := u
  obtain ⟨p',hp',z',_,hz',q',r',e',l',lb⟩ := v
  obtain rfl := hp.unique hp'
  obtain rfl := hz.unique hz'
  exact (H.ring.division_unique (H.ring.division_unique (e.trans e'.symm) l l').1 la lb).2

theorem Fetch.le (u : Fetch H C n t k a) : R.le a t := by
  obtain ⟨p,hp,z,_,hz,q,r,rfl,_⟩ := u
  exact H.ring.trans (H.ring.le_add_left _ _)
    (H.ring.trans (H.ring.le_mul_of_pos_right _ ((H.ring.pos_iff _).mpr hz.ne_zero))
      (H.ring.le_add_right _ _))

variable (H)
include H in
theorem room (C : D) {t : D} (h : R.le (R.len t) (R.len C)) : R.le t (cap R C) := by
  obtain ⟨_,u,hp,_⟩ := H.bit_power (x := C) (H.ring.refl _)
  exact H.ring.trans (H.ring.le_of_lt ((hp.boundary _).mpr h)) u

theorem fetch_top (hz : H.lenOps.Jump (slot H n j) z) (lz : R.le z (cap R C))
    (ht : R.le (R.len t) (slot H n j)) (la : R.le a n) :
    Fetch H C n (H.ring.addFn (H.ring.mulFn a z) t) j a := by
  obtain ⟨p,_,hp,_⟩ := H.bit_power (x := n) (H.ring.refl _)
  refine ⟨p,hp,z,lz,hz,H.ring.emb 0,t,?_,(hz.boundary _).mpr ht,
    (hp.boundary _).mpr (H.len_mono la)⟩
  rw [H.ring.zero_mul,H.ring.zero_add]

variable (hi : 1 ≤ i)
include hi

theorem jump_slot (hz : H.lenOps.Jump (slot H n j) z)
    (hp : H.lenOps.Jump (R.len n) p) :
    H.lenOps.Jump (slot H n (R.succ j)) (H.ring.mulFn p z) := by
  rw [next_slot,H.ring.mul_comm,H.add_eq,H.mul_eq]
  exact H.jump_mul hi hz hp

theorem fits_top (hz : H.lenOps.Jump (slot H n j) z)
    (ht : R.le (R.len t) (slot H n j)) (la : R.le a n) :
    R.le (R.len (H.ring.addFn (H.ring.mulFn a z) t)) (slot H n (R.succ j)) := by
  obtain ⟨p,_,hp,_⟩ := H.bit_power (x := n) (H.ring.refl _)
  apply ((jump_slot H hi hz hp).boundary _).mp
  have al := H.ring.mul_le_mul_right z (H.ring.discrete
    ((hp.boundary _).mpr (H.len_mono la)))
  rw [H.ring.add_mul,H.ring.one_mul] at al
  exact H.ring.lt_of_lt_of_le ((H.ring.add_lt_left _ _ _).mpr
    ((hz.boundary _).mpr ht)) al

variable {H}
theorem Fetch.keep (u : Fetch H C n t k a) (l : H.ring.LT k j)
    (hs : H.lenOps.Jump (slot H n j) z) (b : D) :
    Fetch H C n (H.ring.addFn (H.ring.mulFn b z) t) k a := by
  obtain ⟨p,hp,w,lw,hw,q,r,e,lr,la⟩ := u
  have hd := jump_slot H hi hw hp
  have l' := H.ring.mul_le_mul_right (R.len n) ((H.ring.lt_iff _ _).mp l)
  rw [H.add_eq,H.emb_one] at l'
  have lo := (hd.index_le hs).mpr l'
  obtain ⟨d,ed⟩ := FragScale.pow_dvd H.ring ((H.ind.weak hi) _ FragScale.shape FragScale.fresh)
    (H.jump_pow hi hd) (H.jump_pow hi hs) lo
  refine ⟨p,hp,w,lw,hw,H.ring.addFn (H.ring.mulFn b d) q,r,?_,lr,la⟩
  rw [H.ring.add_mul _ q p,H.ring.add_assoc _ _ a,H.ring.add_mul,H.ring.add_assoc,e,
    H.ring.mul_assoc (H.ring.mulFn b d),H.ring.mul_assoc b,H.ring.mul_comm d,ed]

variable (H)
abbrev Rule (D : Type) := D → D → D → Prop

/-- A trace of d steps of a possibly position-dependent transition. -/
def Rows (C n : D) (S : Rule D) (a d b : D) : Prop :=
  R.le d (R.len C) ∧
  ∃ t, R.le t (cap R C) ∧ R.le (R.len t) (slot H n (R.succ d)) ∧
    Fetch H C n t R.zero a ∧ Fetch H C n t d b ∧
    ∀ k, R.le k (R.len C) → ¬ R.le d k →
      ∃ u, R.le u n ∧ ∃ v, R.le v n ∧
      Fetch H C n t k u ∧ Fetch H C n t (R.succ k) v ∧ S k u v

variable {H} {S : Rule D} {d c : D}

omit hi in
theorem Rows.nil (l : R.le (R.len n) (R.len C)) (la : R.le a n) :
    Rows H C n S a R.zero a := by
  have least (x : D) : R.le R.zero x := by rw [← H.emb_zero]; exact H.ring.least _
  have el := H.len_mono la
  have e : Fetch H C n a R.zero a := by
    have h0 := H.lenOps.jump_zero
    rw [H.emb_zero] at h0
    have lz : R.le (H.ring.emb 1) (cap R C) := by
      unfold cap Functional.Ops.succ
      rw [← H.emb_one,← H.add_eq]
      exact H.ring.le_add_left _ _
    have hz : H.lenOps.Jump (slot H n R.zero) (H.ring.emb 1) := by
      rw [zero_slot]; exact h0
    have out := fetch_top H hz lz (t := R.zero)
      (by rw [zero_slot,H.len_zero]; exact H.ring.refl _) la
    rwa [H.ring.mul_one,← H.emb_zero,H.ring.add_zero,H.emb_zero] at out
  refine ⟨least _,a,room H _ (H.ring.trans el l),?_,e,e,fun k _ u => (u (least k)).elim⟩
  rw [next_slot,zero_slot,← H.emb_zero,H.ring.zero_add]
  exact el

theorem Rows.snoc (r : Rows H C n S a d b) (lc : R.le c n) (lb : R.le b n)
    (ld : R.le (R.succ d) (R.len C))
    (l : R.le (slot H n (R.succ (R.succ d))) (R.len C)) (s : S d b c) :
    Rows H C n S a (R.succ d) c := by
  obtain ⟨_,t,_,st,u,v,g⟩ := r
  have l' := l
  rw [next_slot H n (R.succ d)] at l'
  obtain ⟨z,lz,hz,_⟩ := H.bit_power (x := C) (H.ring.trans (H.ring.le_add_right _ _) l')
  have st' := fits_top H hi hz st lc
  have succ (x : D) : R.succ x = H.ring.addFn x (H.ring.emb 1) := by
    rw [H.add_eq,H.emb_one]; rfl
  have lt (x : D) : H.ring.LT x (R.succ x) := by rw [succ]; exact H.ring.lt_succ _
  have z0 : H.ring.LT R.zero (R.succ d) := by
    rw [← H.emb_zero]; exact H.ring.lt_of_le_of_lt (H.ring.least _) (lt _)
  refine ⟨ld,_,room H _ (H.ring.trans st' l),st',u.keep hi z0 hz c,
    fetch_top H hz lz st lc,?_⟩
  intro k lk hk
  rw [succ] at hk
  have kd := (H.ring.lt_succ_iff _ _).mp hk
  rcases H.ring.lt_or_eq_of_le kd with kl|rfl
  · obtain ⟨y,ly,w,lw,hy,hw,h⟩ := g k lk kl
    have sk : H.ring.LT (R.succ k) (R.succ d) := by
      rw [succ,succ,H.ring.add_lt]; exact kl
    exact ⟨_,ly,_,lw,hy.keep hi (H.ring.lt_trans kl (lt d)) hz c,hw.keep hi sk hz c,h⟩
  · exact ⟨_,lb,_,lc,v.keep hi (lt _) hz c,fetch_top H hz lz st lc,s⟩

end SIT.FragCount
