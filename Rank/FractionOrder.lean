import Rank.Carrier
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The positive-denominator order on the fraction field
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} 


namespace Fraction
variable {R K : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Field K]
  (v : R →+* K) (inj : Function.Injective v)
  (cover : ∀ z, ∃ x y, 0 < y ∧ z = v x/v y)
  {x y : R} {j k : K}

def Cone (z : K) := ∃ a b, 0 ≤ a ∧ 0 < b ∧ z = v a/v b

theorem zero : Cone v 0 := ⟨0,1,le_rfl,zero_lt_one,by simp⟩
theorem lift (h : 0 ≤ x) : Cone v (v x) := ⟨x,1,h,zero_lt_one,by simp⟩
include inj
omit [IsStrictOrderedRing R] in
theorem nz (h : 0 < x) : v x ≠ 0 := fun e => h.ne' (inj (e.trans (map_zero v).symm))

theorem unlift (h : Cone v (v x)) : 0 ≤ x := by
  obtain ⟨a,b,p,q,u⟩ := h
  have e : x*b=a := inj (by rw [map_mul]; exact (eq_div_iff (nz v inj q)).mp u)
  exact nonneg_of_mul_nonneg_left (e.ge.trans' p) q

theorem cone_add (p : Cone v j) (q : Cone v k) : Cone v (j+k) := by
  obtain ⟨a,b,l,h,rfl⟩ := p
  obtain ⟨c,d,g,s,rfl⟩ := q
  exact ⟨a*d+b*c,b*d,add_nonneg (mul_nonneg l s.le) (mul_nonneg h.le g),mul_pos h s,
    by rw [map_add,map_mul,map_mul,map_mul,div_add_div _ _ (nz v inj h) (nz v inj s)]⟩

omit inj in
theorem cone_mul (p : Cone v j) (q : Cone v k) : Cone v (j*k) := by
  obtain ⟨a,b,l,h,rfl⟩ := p
  obtain ⟨c,d,g,s,rfl⟩ := q
  exact ⟨a*c,b*d,mul_nonneg l g,mul_pos h s,by rw [map_mul,map_mul,div_mul_div_comm]⟩

theorem trivial_inter (p : Cone v j) (q : Cone v (-j)) : j=0 := by
  obtain ⟨a,b,l,h,rfl⟩ := p
  obtain ⟨c,d,g,s,u⟩ := q
  rw [← neg_div] at u
  have e : (-a)*d=c*b := inj (by
    rw [map_mul,map_neg,map_mul]
    exact (div_eq_div_iff (nz v inj h) (nz v inj s)).mp u)
  have t := mul_nonneg g h.le
  rw [←e,neg_mul] at t
  have z := le_antisymm (neg_nonneg.mp t) (mul_nonneg l s.le)
  rw [(mul_eq_zero.mp z).resolve_right s.ne',map_zero,zero_div]

include cover

omit inj in
theorem total (z : K) : Cone v z ∨ Cone v (-z) := by
  obtain ⟨x,y,h,rfl⟩ := cover z
  rcases le_total 0 x with e|e
  · exact .inl ⟨x,y,e,h,rfl⟩
  exact .inr ⟨-x,y,neg_nonneg.mpr e,h,by rw [map_neg,neg_div]⟩

def order (inj : Function.Injective v) (cover : ∀ z, ∃ x y, 0 < y ∧ z = v x/v y) :
    LinearOrder K where
  le j k := Cone v (k-j)
  le_refl a := by rw [sub_self]; exact zero v
  le_trans a b c h k := by simpa using cone_add v inj h k
  le_antisymm a b h k := by
    rw [← sub_eq_zero]
    exact trivial_inter v inj k (by rwa [neg_sub])
  le_total a b := by simpa only [neg_sub] using total v cover (b-a)
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem strict_ring : letI := order v inj cover; IsStrictOrderedRing K := by
  letI := order v inj cover
  have c (x : K) : 0 ≤ x ↔ Cone v x := by change Cone v (x-0) ↔ _; rw [sub_zero]
  haveI : IsOrderedAddMonoid K := by
    refine { add_le_add_left := ?_ }
    intro a b h z
    change Cone v (z+b-(z+a))
    simpa only [add_sub_add_left_eq_sub] using (show Cone v (b-a) from h)
  haveI : ZeroLEOneClass K := ⟨(c 1).mpr (by rw [← map_one v]; exact lift v zero_le_one)⟩
  apply IsStrictOrderedRing.of_mul_pos
  intro a b p q
  exact ((c _).mpr (cone_mul v ((c _).mp p.le) ((c _).mp q.le))).lt_of_ne
    (Ne.symm (mul_ne_zero p.ne' q.ne'))

theorem le : letI := order v inj cover; v x ≤ v y ↔ x ≤ y := by
  letI := order v inj cover
  change Cone v (v y-v x) ↔ _
  rw [← map_sub,← sub_nonneg]
  exact ⟨unlift v inj,lift v⟩

end Fraction

theorem carrier_exists (m : Engine) :
    ∃ (K : Type) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K),
      Nonempty (m.Carrier K) := by
  let K := FractionRing m.Z
  let v : m.Z →+* K := algebraMap m.Z K
  have inj : Function.Injective v := IsFractionRing.injective _ _
  have cancel {L : Type} [Field L] (x y : L) : -x / -y = x/y := by rw [neg_div,div_neg,neg_neg]
  have cover (z : K) : ∃ x y, 0 < y ∧ z = v x/v y := by
    obtain ⟨x,y,h,rfl⟩ := IsFractionRing.div_surjective (A := m.Z) z
    rcases lt_or_gt_of_ne (mem_nonZeroDivisors_iff_ne_zero.mp h) with g|g
    · exact ⟨-x,-y,neg_pos.mpr g,by rw [map_neg,map_neg]; exact (cancel _ _).symm⟩
    exact ⟨x,y,g,rfl⟩
  letI : LinearOrder K := Fraction.order v inj cover
  letI : IsStrictOrderedRing K := Fraction.strict_ring v inj cover
  refine ⟨K,inferInstance,inferInstance,inferInstance,⟨{
    val := fun a => v (incl a)
    zero := by rw [incl_zero,map_zero]
    one := by rw [incl_one,map_one]
    add := fun x y => by rw [incl_add,map_add]
    mul := fun x y => by rw [incl_mul,map_mul]
    le := (Fraction.le v inj cover).trans incl_le
    fraction := ?_ }⟩⟩
  intro z
  obtain ⟨x,y,h,rfl⟩ := cover z
  obtain ⟨c,l,rfl⟩ := Z.pos.mp h
  obtain ⟨a,b,e⟩ : ∃ a b, x = incl a - incl b := by
    induction x using Z.ind with
    | h a b => exact ⟨a,b,by simp [sub_eq_add_neg,incl,Z.neg,Z.add]⟩
  exact ⟨a,b,c,l,by rw [e,map_sub]⟩


end
end Rank.Engine

