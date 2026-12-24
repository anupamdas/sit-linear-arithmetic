import Rank.Transition
import Rank.Atlas

/-!
# Net of transitions forced by the positive fields of one Cantor row

No part of the tape outside this row is constrained. The width and the
origin of the tape can vary with the input.
-/

namespace Rank
open SIT SIT.FragBuss
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {T : Trail A} {R : Ops D} {a w i j b : K}

namespace Trail

theorem h2 (T : Trail A) : T.h*T.h ≤ A.P T.h := by
  have h := T.deep 4
  rw [Nat.cast_ofNat] at h
  exact A.square T.hz h.le

theorem margin (T : Trail A) : (T.h*T.h + 3*T.h)/2 + 1 ≤ T.final := by
  have p := A.dominates T.hz T.deep (Modest.base _) 3
  have q := A.dominates T.zp T.large (Modest.base _) 2
  rw [Nat.cast_ofNat] at p q
  linarith [T.bound,T.large.big,T.h2]

theorem f1 (T : Trail A) : 1 ≤ T.final :=
  (A.pge T.zp (A.ppos T.h).le).trans T.bound

theorem residual {j : K} (T : Trail A) (p : 0 ≤ j) (e : j ≤ T.h) :
    0 ≤ cantor 0 j ∧ cantor 0 j + 1 ≤ T.final := by
  unfold cantor
  constructor
  · positivity
  · linarith [mul_self_le_mul_self p e,T.margin]

end Trail

namespace Binary
variable (A)

theorem round_field (p : 0 ≤ i) (l : 1 ≤ j)
    (bp : 0 < b) (u : i ≤ j*b) :
    ∃ k, A.Z k ∧ 1 ≤ k ∧ k ≤ j ∧ (k-1)*b ≤ i ∧ i ≤ (k+1)*b := by
  have f : A.fl (i/b) ≤ j := (A.floor_le _).trans ((div_le_iff₀ bp).mpr u)
  have g := (div_lt_iff₀ bp).mp (A.floor_gt (i/b))
  rcases lt_or_ge (A.fl (i/b)) 1 with e|e
  · have w := mul_le_mul_of_nonneg_right (add_le_add_left e.le 1) bp.le
    exact ⟨1,A.one,le_rfl,l,by simpa,by linarith⟩
  have m := (le_div_iff₀ bp).mp (A.floor_le (i/b))
  exact ⟨_,A.floor_int _,e,f,by linarith,g.le⟩

end Binary

def Row (A : Binary K) (x a b w h : K) :=
  ∀ j, A.Z j → 1 ≤ j → j ≤ h → A.Lit x (a+w*cantor b j) w

theorem cantor_sum (b j : K) : cantor b j = cantor b 0 + j*b + cantor 0 j := by
  unfold cantor
  ring

namespace Face
variable (V : Face A R) {t : D}

theorem row_net (q : Row A (V.val t) a T.final w T.h) (pw : 1 ≤ w) :
    V.Net t (a+w*cantor T.final 0) (T.h*(w*T.final)) (2*(w*T.final)) := by
  intro i hi
  have wp : 0 ≤ w := zero_le_one.trans pw
  have m := mul_pos (zero_lt_one.trans_le pw) T.fp
  obtain ⟨j,z,l,u,g,f⟩ := A.round_field (V.nn i) T.deep.big.le m hi
  obtain ⟨k,e,r,s⟩ := V.lit_flip (q j z l u)
  obtain ⟨c,d⟩ := T.residual (zero_le_one.trans l) u
  rw [cantor_sum T.final j] at r s
  refine ⟨k,e,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [mul_nonneg wp c]
  · linarith [mul_le_mul_of_nonneg_left d wp]

end Face
end Rank

