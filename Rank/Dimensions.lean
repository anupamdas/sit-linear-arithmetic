import Rank.Long

/-!
# Length parameters and their actual scale

We use the binary length inequalities directly. The threshold between
short and long blocks is any integer N with 64 |N| ≤ |n| ≤ c |N|
for a standard c. No fixed power of the witness is assumed to lie
in the sparse structure.
-/

namespace Rank
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {T : Trail A} {x y m l N u h w : K}

namespace Binary
variable (A)

theorem linear (z : A.Z x) (p : 0 ≤ x) : x+1 ≤ A.P x := by
  apply A.induction (.add .var (.val 1)) (.exp .var) A.zero z le_rfl p
  · rw [A.pzero,zero_add]
  intro i a b _ e
  rw [A.psucc a]
  linarith

theorem deep_power (z : A.Z x) (p : Unlimited (A.P x)) : Unlimited x := by
  intro n
  apply lt_of_not_ge
  intro e
  have j := A.pmono z (A.cast n) e
  rw [A.standard] at j
  exact not_le.mpr (p _) j

theorem floor_nn (p : 0 ≤ x) : 0 ≤ A.fl x := by
  apply le_of_not_gt
  intro h
  linarith [A.step (A.floor_int _) A.zero h,A.floor_gt x]

structure Length (x l : K) : Prop where
  z : A.Z l
  pos : 1 ≤ l
  high : x < A.P l
  low : A.P l ≤ 2*x

namespace Length
variable {A}

theorem xp (a : A.Length x l) : 0 < x := by linarith [a.low,A.ppos l]

theorem mono (a : A.Length x l) (b : A.Length y u) (e : x ≤ y) : l ≤ u := by
  apply le_of_not_gt
  intro f
  linarith [A.double b.z a.z f,b.high,a.low]

theorem increase (a : A.Length x l) (e : Modest G.n x) :
    ∃ c : ℕ, l ≤ G.L+(c:K) := by
  obtain ⟨c,v⟩ := e
  have t : x < A.P (G.L+c) := by
    rw [A.padd G.lZ (A.cast _),mul_comm]
    have h := A.linear (A.cast c) (Nat.cast_nonneg _)
    exact v.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by linarith) G.limit
      (zero_le_one.trans G.one_n) (A.ppos _))
  refine ⟨c,le_of_not_gt (fun f => ?_)⟩
  linarith [a.low,A.double (A.add G.lZ (A.cast _)) a.z f]

theorem modest (a : A.Length x l) (e : Modest G.n x) : Modest G.L l := by
  obtain ⟨c,v⟩ := a.increase e
  exact ((Modest.base _).add (Modest.num c G.nl)).mono v

end Length
end Binary

structure Threshold (G : Grid A) (N u : K) : Prop where
  len : A.Length N u
  big : Modest u G.L
  cut : 64*u ≤ G.L

structure Dimensions (A : Binary K) (m l h w : K) : Prop where
  len : A.Length m l
  hz : A.Z h
  hp : 1 ≤ h
  first : 1 < h → 16*A.P h ≤ l
  last : l ≤ 32*A.P h
  wp : 1 ≤ w
  width : w ≤ 3*h+3

namespace Dimensions

theorem hle (d : Dimensions A m l h w) : h ≤ l := by
  rcases d.hp.eq_or_lt with e|e
  · exact e.ge.trans d.len.pos
  linarith [A.linear d.hz (zero_le_one.trans d.hp),d.first e]

theorem sized (d : Dimensions A m l h w) (q : Threshold G N u)
    (e : N ≤ m) : Modest (A.P h) G.L :=
  q.big.trans ⟨32,by rw [Nat.cast_ofNat]; exact (q.len.mono d.len e).trans d.last⟩

theorem deep (d : Dimensions A m l h w) (q : Threshold G N u)
    (e : N ≤ m) (lg : Unlimited G.L) : Unlimited h :=
  A.deep_power d.hz (lg.down (d.sized q e))

theorem long (d : Dimensions A m l T.h w) (q : Threshold G N u)
    (e : N ≤ m) (f : Modest G.n m) : Long G T m w := by
  have f1 := d.first T.deep.big
  have a := d.len.modest f
  have b := a.mono d.hle
  have z := A.zmul 16 T.zp
  rw [Nat.cast_ofNat] at z
  obtain ⟨c,t⟩ := d.len.increase f
  refine ⟨d.sized q e,(A.pmono z d.len.z f1).trans d.len.low,⟨c,f1.trans t⟩,?_,d.wp⟩
  have u3 := Modest.num 3 G.nl
  rw [Nat.cast_ofNat] at u3
  exact (((b.add b).add b).add u3).mono (by linarith [d.width])

end Dimensions
end Rank

