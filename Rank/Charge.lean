import Rank.Thick

/-!
# Combining the integral parts of two sparse representations
-/

namespace Rank.Spectrum
open Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (S : Spectrum K) {B C x y a : K}

def Charge (B x : K) : Prop :=
  ∃ (s : Finset K) (f : K → K),
    S.b ∈ s ∧ (∀ t ∈ s, S.scale t) ∧ (∀ t, S.integer (f t)) ∧
    (∀ t, t ∉ s → f t = 0) ∧ (∑ t ∈ s, S.cost t (f t)) ≤ B ∧ x = ∑ t ∈ s, f t*t

theorem free (a : K) : S.cost a 0 = 0 := by simp [cost]

theorem single (base : S.scale S.b) (ha : S.scale a) (hx : S.integer x)
    (h : S.cost a x ≤ B) : S.Charge B (x*a) := by
  let f := fun t => if t = a then x else 0
  let s : Finset K := insert S.b {a}
  have mem : a ∈ s := by simp [s]
  have z : ∀ t, t ≠ a → f t = 0 := fun t e => if_neg e
  refine ⟨s,f,by simp [s],?_,?_,?_,?_,?_⟩
  · intro t ht
    simp only [s,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  · intro t
    unfold f
    split
    · exact hx
    · exact S.zero
  · exact fun t ht => z t (fun e => ht (e.symm ▸ mem))
  · rw [sum_eq_single a (fun t _ e => by rw [z _ e,S.free]) (by simp [mem])]
    simpa only [f,if_true] using h
  · rw [sum_eq_single a (fun t _ e => by rw [z _ e,zero_mul]) (by simp [mem])]
    simp [f]

theorem uncharged (base : S.scale S.b) (h : 0 ≤ B) : S.Charge B 0 := by
  simpa only [zero_mul] using S.single base base S.zero ((S.free _).trans_le h)

theorem add_cost (t a b : K) : S.cost t (a+b) ≤ S.cost t a + S.cost t b := by
  unfold cost
  split
  · simp
  exact abs_add_le ..

variable {S}

theorem Charge.inc (h : S.Charge B x) (g : B ≤ C) : S.Charge C x := by
  obtain ⟨s,f,a,b,c,d,e,u⟩ := h
  exact ⟨s,f,a,b,c,d,e.trans g,u⟩

theorem Charge.add (h : S.Charge B x) (g : S.Charge C y) : S.Charge (B+C) (x+y) := by
  obtain ⟨s,f,hb,hs,hf,hz,hc,rfl⟩ := h
  obtain ⟨t,l,_,ht,hl,lz,lc,rfl⟩ := g
  have su : s ⊆ s ∪ t := subset_union_left
  have tu : t ⊆ s ∪ t := subset_union_right
  refine ⟨s ∪ t,fun a => f a + l a,su hb,?_,?_,?_,?_,?_⟩
  · exact fun a e => (mem_union.mp e).elim (hs a) (ht a)
  · intro a
    simpa only [zero_sub,sub_neg_eq_add] using S.sub (hf a) (S.sub S.zero (hl a))
  · intro a e
    simp only [hz _ (fun u => e (su u)),lz _ (fun u => e (tu u)),add_zero]
  · apply le_trans (sum_le_sum (fun i _ => S.add_cost i (f i) (l i)))
    rw [sum_add_distrib,←sum_subset su (f := fun i => S.cost i (f i))
      (fun i _ e => by simp only [hz i e,S.free]),←sum_subset tu (f := fun i => S.cost i (l i))
      (fun i _ e => by simp only [lz i e,S.free])]
    exact add_le_add hc lc
  · simp only [add_mul,sum_add_distrib]
    rw [←sum_subset su (f := fun i => f i*i) (fun i _ e => by simp only [hz i e,zero_mul]),
      ←sum_subset tu (f := fun i => l i*i) (fun i _ e => by simp only [lz i e,zero_mul])]

end Rank.Spectrum
