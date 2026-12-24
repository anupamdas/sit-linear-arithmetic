import Rank.Literal
import Rank.NoNet

/-!
# A nonzero field with leading zero forces a transition inside it

The calculation works for ambient integers and yields a transition of
the supplied tape in the sense of the actual functional bit test.
-/

namespace Rank
open SIT SIT.FragBuss SIT.Sharp
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {x y i j k w : K} {R : Ops D}

namespace Binary
variable (A)

theorem part_eq (z : A.Z y) (a : y*A.P i ≤ x) (b : x < (y+1)*A.P i) :
    A.part x i = y :=
  A.floor_eq z ((le_div_iff₀ (A.ppos i)).mpr a) ((div_lt_iff₀ (A.ppos i)).mpr b)

theorem shift_part (x : K) (a : A.Z i) (b : A.Z j) (p : 0 ≤ j) :
    A.part x (i+j) = A.part (A.part x i) j := by
  have x1 := A.part_le x i
  have x2 := A.part_lt x i
  have y1 := A.part_le (A.part x i) j
  have y2 := A.part_lt (A.part x i) j
  have f := A.step (A.part_int ..) (A.mul (A.add (A.part_int ..) A.one) (A.pint b p)) y2
  apply A.part_eq (A.part_int ..)
  · rw [A.padd a b,mul_comm (A.P i),←mul_assoc]
    exact (mul_le_mul_of_nonneg_right y1 (A.ppos i).le).trans x1
  rw [A.padd a b,mul_comm (A.P i),←mul_assoc]
  exact x2.trans_le (mul_le_mul_of_nonneg_right f (A.ppos i).le)

theorem read_field {b r : K} (i0 : A.Z i) (k0 : A.Z k) (p : 0 ≤ k)
    (z : A.Z b) (a : A.part x i = b*A.P k + r) (l : 0 ≤ r) (u : r < A.P k) :
    A.part x (i+k) = b := by
  rw [A.shift_part x i0 k0 p]
  exact A.part_eq z (by linarith) (by linarith)

theorem field_int (x i : K) (w0 : A.Z w) (p : 0 ≤ w) : A.Z (A.field x i w) :=
  A.sub (A.part_int ..) (A.mul (A.pint w0 p) (A.part_int ..))

theorem turn (iz : A.Z i) (wz : A.Z w) (kz : A.Z k) (kp : 0 ≤ k)
    (l : k+2 ≤ w)
    (a : A.P k ≤ A.field x i w) (b : A.field x i w < A.P (k+1)) :
    A.change x (i+k) := by
  let r := A.field x i w
  let q := A.P (w-(k+2))*A.part x (i+w)
  have z : A.Z q :=
    A.mul (A.pint (A.sub wz (A.add kz A.two)) (sub_nonneg.mpr l)) (A.part_int ..)
  have h : A.part x i = q*A.P (k+2)+r := by
    unfold q r field
    rw [mul_right_comm,← A.padd (A.sub wz (A.add kz A.two)) (A.add kz A.two),
      sub_add_cancel]
    ring
  rw [A.psucc kz] at b
  have d : A.part x (i+k+2) = q := by
    rw [add_assoc]
    exact A.read_field iz (A.add kz A.two) (by linarith) z h
      ((A.ppos _).le.trans a) (by rw [A.pjump kz]; unfold r; linarith [A.ppos k])
  have c : A.part x (i+k) = 4*q+1 := by
    have z4 : A.Z 4 := by simpa only [Nat.cast_ofNat] using A.cast 4
    rw [A.pjump kz] at h
    exact A.read_field (r := r-A.P k) iz kz kp (A.add (A.mul z4 z) A.one) (by linarith)
      (sub_nonneg.mpr a) (by unfold r; linarith)
  intro e
  by_cases bit : A.bit x (i+k)
  · have g := e.mp bit
    unfold Binary.bit at bit g
    rw [show i+k+1+1=i+k+2 by ring] at g
    linarith
  · have f := (A.pair_value x (A.add iz kz)).1.mpr ⟨bit,mt e.mpr bit⟩
    linarith

structure Lit (x i w : K) : Prop where
  iz : A.Z i
  ip : 0 ≤ i
  wz : A.Z w
  wp : 1 ≤ w
  occupied : 0 < A.field x i w
  top : A.field x i w < A.P (w-1)

end Binary

namespace Face
variable (V : Face A R)

include V in
theorem peak (yz : A.Z y) (yp : 0 < y) :
    ∃ k, A.Z k ∧ 0 ≤ k ∧ A.P k ≤ y ∧ y < A.P (k+1) := by
  obtain ⟨t,ht⟩ := V.full y yz yp.le
  have h := V.limit t
  rw [ht] at h
  rcases V.high t with bad|⟨u,e,_⟩
  · rw [bad,V.zero,A.pzero] at h
    linarith [A.step A.zero yz yp]
  rw [e,V.succ] at h
  refine ⟨V.val u,V.int _,V.nn _,?_,h⟩
  apply le_of_not_gt
  intro n
  have l := V.least (x := t) (V.int u) (V.nn u) (by rwa [ht])
  rw [e,V.succ] at l
  linarith

theorem lit_flip {t : D} (c : A.Lit (V.val t) i w) :
    ∃ j, flip (R := R) t j ∧ i ≤ V.val j ∧ V.val j + 2 ≤ i+w := by
  obtain ⟨k,kz,kp,kl,ku⟩ := V.peak
    (A.field_int _ _ c.wz (zero_le_one.trans c.wp)) c.occupied
  have a : k < w-1 := lt_of_not_ge (fun e =>
    (not_le.mpr (kl.trans_lt c.top)) (A.pmono (A.sub c.wz A.one) kz e))
  have b := A.step kz (A.sub c.wz A.one) a
  have f := A.turn c.iz c.wz kz kp (by linarith) kl ku
  obtain ⟨j,h⟩ := V.full _ (A.add c.iz kz) (add_nonneg c.ip kp)
  refine ⟨j,?_,by linarith,by linarith⟩
  rwa [flip,V.read_bit,V.read_bit,V.succ,h]

end Face
end Rank

