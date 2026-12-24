import Rank.Support

/-!
# Scale assumptions for a window of bit positions

A usable bin width B may be a very small fixed power of the reference
length. Its logarithm must still be large enough to permit a standard
finite number of bins. Apart from that it just has to dominate the
logarithmic displacement. These conditions are separated from the
geometry of the grid.
-/

namespace Rank
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Binary
variable (A : Binary K) {d : K}

def dyadic : Scale K where
  carrier x := ∃ i, A.Z i ∧ x = A.P i
  pos := by rintro _ ⟨i,_,rfl⟩; exact A.ppos _
  quot := by
    rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
    exact ⟨_,A.sub hi hj,(A.psub hi hj).symm⟩
  gap := by
    rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ h
    exact A.double hi hj (lt_of_not_ge (fun l => (not_le.mpr h) (A.pmono hj hi l)))

theorem dy_one : A.dyadic.carrier 1 := ⟨0,A.zero,A.pzero.symm⟩

theorem dy_pow (h : A.dyadic.carrier d) (n : ℕ) : A.dyadic.carrier (d^n) := by
  induction n with
  | zero => rw [pow_zero]; exact A.dy_one
  | succ n ih =>
    obtain ⟨j,hj,e⟩ := ih
    obtain ⟨i,hi,rfl⟩ := h
    rw [pow_succ,e]
    exact ⟨_,A.add hj hi,(A.padd hj hi).symm⟩

theorem int_ge (h : A.dyadic.carrier d) (hd : 1 ≤ d) : A.Z d := by
  obtain ⟨j,hj,rfl⟩ := h
  exact A.pint hj ((A.order A.zero hj).mp (A.pzero.trans_le hd))

end Binary

variable {A : Binary K} {G : Grid A} {H B d : K}

structure Big (G : Grid A) (B : K) : Prop where
  dy : A.dyadic.carrier B
  l : 1 ≤ B
  room (m : ℕ) : (m:K)*G.L ≤ B
  spans : ∀ x, Modest G.n x → ∃ r : ℕ, x ≤ B^r

structure Window (G : Grid A) (H : K) where
  S : Spectrum K
  base : S.scale S.b
  top : S.R = G.R
  line : S.scale G.R
  ints : S.integer = A.Z
  hp : 0 < H
  tiny : Tiny H G.L
  keys : ∀ c, G.key c → S.scale c ∨ Tiny H (G.L*c)
  separation : 2*H*S.Q ≤ S.b
  budget : ∀ m d : ℕ, ∃ B, Big G B ∧ (2*((m+1:ℕ):K)*B)^(2^d) < S.Q

namespace Big
variable (b : Big G B)

include b in
theorem halves (hd : 0 ≤ d) (h : Modest G.n d) :
    ∃ f : Finset K, 0 ∈ f ∧ ∀ v, (∃ j, A.Z j ∧ 0 ≤ j ∧ v = d/A.P j) →
      ∃ c ∈ f, ∃ u, A.dyadic.carrier u ∧ A.Z u ∧ |u| ≤ B ∧ |v-u*c| ≤ 1 := by
  classical
  obtain ⟨r,e⟩ := b.spans d h
  let L := fun j : ℕ => d/B^j
  let s := (range (r+1)).image L
  refine ⟨insert 0 s,mem_insert_self ..,?_⟩
  rintro _ ⟨j,hj,lj,rfl⟩
  by_cases a : d ≤ A.P j
  · refine ⟨0,mem_insert_self ..,1,A.dy_one,A.one,by rw [abs_one]; exact b.l,?_⟩
    rw [mul_zero,sub_zero,abs_of_nonneg (div_nonneg hd (A.ppos j).le)]
    exact (div_le_one (A.ppos j)).mpr a
  have top : ∃ t : ℕ, A.P j ≤ B^t := ⟨r,(le_of_not_ge a).trans e⟩
  let t := Nat.find top
  have tr : t ≤ r := Nat.find_min' top ((le_of_not_ge a).trans e)
  have lt : A.P j ≤ B^t := Nat.find_spec top
  let u := B^t/A.P j
  have dy : A.dyadic.carrier u := A.dyadic.quot (A.dy_pow b.dy t) ⟨j,hj,rfl⟩
  have lo : 1 ≤ u := (one_le_div (A.ppos j)).mpr lt
  have upper : u ≤ B := by
    apply (div_le_iff₀ (A.ppos j)).mpr
    by_cases ht : t = 0
    · rw [ht,pow_zero]
      exact one_le_mul_of_one_le_of_one_le b.l (A.pge hj lj)
    have m := Nat.find_min top (show t-1 < Nat.find top by change t-1 < t; omega)
    rw [mul_comm]
    nth_rw 1 [show t=t-1+1 by omega]
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge m) (zero_le_one.trans b.l)
  refine ⟨L t,mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega))),
    u,dy,A.int_ge dy lo,(abs_of_pos (A.dyadic.pos dy)).trans_le upper,?_⟩
  have eq : u * L t = d/A.P j := by
    unfold u L
    field_simp [(A.ppos j).ne',pow_ne_zero t (A.dyadic.pos b.dy).ne']
    ring
  rw [eq,sub_self,abs_zero]
  exact zero_le_one

end Big
end Rank
