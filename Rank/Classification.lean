import Rank.Charge
import Rank.Windows

/-!
# Finite classes of representations

A class is specified by a list of coefficients. Its coordinates may
vary over the small positive powers of two. At every sum the lists
concatenate and the cost bounds add. Adjoining zero at each stage
makes a finite union a special case of the sum rule.
-/

namespace Rank.Window
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {B C H x y : K} {d e : ℕ}
  {v w : ℕ → K} {p q : K → Prop} (W : Window G H)

def Describes (B : K) (d : ℕ) (v : ℕ → K) (x : K) :=
  ∃ (u : ℕ → K) (a z : K),
    (∀ i ∈ range d, A.dyadic.carrier (u i) ∧ W.S.Small B (u i)) ∧
    W.S.Charge B a ∧ Tiny H z ∧ x = a + (∑ i ∈ range d, u i * v i) + z

def Classified (p : K → Prop) :=
  ∃ d m : ℕ, ∀ B, Big G B → ∃ s : Finset (ℕ → K),
    ∀ x, (p x ∨ x = 0) → ∃ v ∈ s, W.Describes ((m:K)*B) d v x

def join (d : ℕ) (u v : ℕ → K) (j : ℕ) : K := if j < d then u j else v (j-d)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem join_l (d : ℕ) (u v : ℕ → K) {j : ℕ} (h : j < d) :
    join d u v j = u j := if_pos h

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem join_r (d : ℕ) (u v : ℕ → K) (j : ℕ) :
    join d u v (d+j) = v j := by simp [join]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem join_sum (d e : ℕ) (a b v w : ℕ → K) :
    (∑ i ∈ range (d+e), join d a b i * join d v w i) =
      (∑ i ∈ range d, a i * v i) + ∑ i ∈ range e, b i * w i := by
  rw [sum_range_add]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i hi
    rw [join_l _ _ _ (mem_range.mp hi),join_l _ _ _ (mem_range.mp hi)]
  · simp only [join_r]

variable {W}

theorem Describes.append (h : W.Describes B d v x) (g : W.Describes C e w y)
    (lb : 0 ≤ B) (lc : 0 ≤ C) :
    W.Describes (B+C) (d+e) (join d v w) (x+y) := by
  obtain ⟨a,r,s,ha,hr,hs,rfl⟩ := h
  obtain ⟨b,u,t,hb,hu,ht,rfl⟩ := g
  refine ⟨join d a b,r+u,s+t,?_,hr.add hu,hs.add ht,?_⟩
  · intro i hi
    rw [mem_range] at hi
    by_cases e : i < d
    · rw [join_l d _ _ e]
      obtain ⟨p,q,f⟩ := ha _ (mem_range.mpr e)
      exact ⟨p,q,by linarith⟩
    · rw [show join d a b i = b (i-d) from if_neg e]
      obtain ⟨p,q,f⟩ := hb (i-d) (mem_range.mpr (by omega))
      exact ⟨p,q,by linarith⟩
  · rw [join_sum]
    ring

theorem Classified.mono (h : W.Classified p) (r : ∀ i, q i → p i) :
    W.Classified q := by
  obtain ⟨d,m,h⟩ := h
  refine ⟨d,m,fun B b => ?_⟩
  obtain ⟨s,u⟩ := h B b
  exact ⟨s,fun x hx => u x (hx.imp_left (r x))⟩

theorem Classified.merge {r : K → Prop} (h : W.Classified p) (g : W.Classified q)
    (m : ∀ i, r i → ∃ x y, (p x ∨ x = 0) ∧ (q y ∨ y = 0) ∧ x+y=i) :
    W.Classified r := by
  classical
  obtain ⟨d₁,m₁,h⟩ := h
  obtain ⟨d₂,m₂,g⟩ := g
  refine ⟨d₁+d₂,m₁+m₂,fun B b => ?_⟩
  obtain ⟨s,hs⟩ := h B b
  obtain ⟨t,ht⟩ := g B b
  refine ⟨(s ×ˢ t).image (fun f => join d₁ f.1 f.2),?_⟩
  intro i hi
  have f : ∃ x y, (p x ∨ x = 0) ∧ (q y ∨ y = 0) ∧ x+y=i := by
    rcases hi with f|rfl
    · exact m _ f
    · exact ⟨0,0,.inr rfl,.inr rfl,zero_add _⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := f
  obtain ⟨v,hv,hvx⟩ := hs x hx
  obtain ⟨w,hw,hwy⟩ := ht y hy
  refine ⟨_,mem_image_of_mem _ (mem_product.mpr ⟨hv,hw⟩ : (v,w) ∈ s ×ˢ t),?_⟩
  rw [Nat.cast_add,add_mul]
  have lb := zero_le_one.trans b.l
  exact hvx.append hwy (mul_nonneg (Nat.cast_nonneg _) lb) (mul_nonneg (Nat.cast_nonneg _) lb)

theorem Classified.sum (h : W.Classified p) (g : W.Classified q) :
    W.Classified (Grid.cross p q) := by
  apply h.merge g
  rintro i ⟨x,y,hx,hy,e⟩
  exact ⟨x,y,.inl hx,.inl hy,e⟩

theorem Classified.union (h : W.Classified p) (g : W.Classified q) :
    W.Classified (fun x => p x ∨ q x) := by
  apply h.merge g
  rintro i (e|e)
  · exact ⟨i,0,.inl e,.inr rfl,add_zero _⟩
  exact ⟨0,i,.inr rfl,.inl e,zero_add _⟩

end Rank.Window
