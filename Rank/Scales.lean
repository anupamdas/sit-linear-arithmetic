import Rank.Isolation

/-!
# A finite set of scales separated by exponential factors

All quantifiers over exponents below range over the ambient field, with
integer membership. The lower exponent is allowed to depend on a pair.
Only the finite spectrum is enumerated externally.
-/

namespace Rank
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} (G : Grid A) {H x y z v w : K}

def Grid.Beyond (x y : K) :=
  ∃ v, A.Z v ∧ Modest v G.L ∧ A.P v * x ≤ y

structure Scales : Prop where
  huge : Unlimited G.L
  finite : ∃ s : Finset K, ∀ x, x ∈ s ↔ G.key x
  good : ∀ x, G.key x → 0 ≤ x ∧ x < G.R
  apart : ∀ x y, (G.key x ∨ x = G.R) → (G.key y ∨ y = G.R) →
    x < y → G.Beyond x y

structure Between (H : K) : Prop where
  tiny : Tiny H G.L
  root : G.Beyond H G.R
  split : ∀ x, G.key x → G.Beyond x H ∨ G.Beyond H x

variable {G}

theorem Grid.Beyond.more (h : G.Beyond x y) (e : y ≤ z) : G.Beyond x z :=
  let ⟨i,hi,gi,ti⟩ := h
  ⟨i,hi,gi,ti.trans e⟩

theorem Grid.Beyond.less (h : G.Beyond x y) (e : z ≤ x) : G.Beyond z y :=
  let ⟨i,hi,gi,ti⟩ := h
  ⟨i,hi,gi,(mul_le_mul_of_nonneg_left e (A.ppos _).le).trans ti⟩

theorem Grid.Beyond.strict (h : G.Beyond x y) (lg : Unlimited G.L) (p : 0 < x) : x < y := by
  obtain ⟨v,z,g,t⟩ := h
  have a : 1 < A.P v := by
    rw [←A.pzero]
    exact A.pstrict A.zero z (lg.down g).pos
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left p a) t

namespace Scales
variable (s : Scales G)

private theorem common {I : Type*} (f : Finset I) (p q : I → K)
    (ll : ∀ x ∈ f, 0 ≤ p x) (e : ∀ x ∈ f, G.Beyond (p x) (q x)) :
    ∃ v, A.Z v ∧ Modest v G.L ∧ ∀ x ∈ f, A.P v * p x ≤ q x := by
  classical
  induction f using Finset.induction_on with
  | empty => exact ⟨G.L,G.lZ,Modest.base _,by simp⟩
  | @insert a t ha ih =>
    obtain ⟨i,hi,gi,ti⟩ := e a (mem_insert_self ..)
    obtain ⟨j,hj,gj,tj⟩ := ih (fun _ h => ll _ (mem_insert_of_mem h))
      (fun _ h => e _ (mem_insert_of_mem h))
    have m : (A.Z (min i j) ∧ Modest (min i j) G.L) := by
      rcases le_total i j with l|l
      · rw [min_eq_left l]; exact ⟨hi,gi⟩
      · rw [min_eq_right l]; exact ⟨hj,gj⟩
    refine ⟨_,m.1,m.2,?_⟩
    intro x hx
    have u := ll _ hx
    rcases mem_insert.mp hx with rfl|h
    · exact (mul_le_mul_of_nonneg_right (A.pmono m.1 hi (min_le_left ..)) u).trans ti
    · exact (mul_le_mul_of_nonneg_right (A.pmono m.1 hj (min_le_right ..)) u).trans (tj _ h)

include s in
theorem isolate (b : Between G H) : Nonempty (Isolation G H) := by
  classical
  obtain ⟨f,hf⟩ := s.finite
  let c := insert G.R f
  have source (x : K) : x ∈ c ↔ G.key x ∨ x = G.R := by simp only [c,mem_insert,hf,or_comm]
  have hp : 0 < H := by simpa only [Nat.cast_zero,zero_mul] using b.tiny 0
  have rh := b.root.strict s.huge hp
  have cp (x : K) (hx : x ∈ c) : 0 ≤ x := by
    rcases (source x).mp hx with u|rfl
    · exact (s.good x u).1
    · exact (hp.trans rh).le
  let d := insert H c
  have cl : c ⊆ d := subset_insert ..
  have hd : H ∈ d := mem_insert_self ..
  have nn (x : K) (hx : x ∈ d) : 0 ≤ x :=
    (mem_insert.mp hx).elim (fun eq => eq.symm ▸ hp.le) (cp _)
  have fine (x : K) (hx : x ∈ c) : G.Beyond x H ∨ G.Beyond H x := by
    rcases (source x).mp hx with z|rfl
    · exact b.split _ z
    exact .inr b.root
  have below (x : K) (hx : x ∈ c) (a : x ≤ H) : G.Beyond x H :=
    (fine x hx).resolve_right (fun z => (not_le.mpr (z.strict s.huge hp)) a)
  have above (x : K) (hx : x ∈ c) (a : H < x) : G.Beyond H x := by
    apply (fine x hx).resolve_left
    intro e
    exact (not_le.mpr a) (e.strict s.huge (hp.trans a)).le
  let pairs : Finset (K × K) := (d ×ˢ d).filter (fun r => r.1 < r.2)
  have w (p : K × K) (h : p ∈ pairs) : G.Beyond p.1 p.2 := by
    obtain ⟨e,l⟩ := mem_filter.mp h
    obtain ⟨a,b⟩ := mem_product.mp e
    rcases mem_insert.mp a with a|a <;> rcases mem_insert.mp b with b|b
    · exfalso; exact (ne_of_lt l) (a.trans b.symm)
    · rw [a] at l ⊢; exact above _ b l
    · rw [b] at l ⊢; exact below _ a l.le
    exact s.apart _ _ ((source _).mp a) ((source _).mp b) l
  obtain ⟨t,zt,gt,u⟩ := common pairs Prod.fst Prod.snd
    (fun _ h => nn _ (mem_product.mp (mem_filter.mp h).1).1) w
  have strong (x y : K) (hx : x ∈ d) (hy : y ∈ d) (l : x < y) : A.P t*x ≤ y :=
    u (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,l⟩)
  have v := A.sub zt A.one
  have wide : Modest (t-1) G.L := by
    have lb := s.huge.down gt 2
    rw [Nat.cast_ofNat] at lb
    apply gt.trans
    exact ⟨2,by rw [Nat.cast_ofNat]; linarith⟩
  have l := A.pmono v zt (by linarith)
  let large := c.filter (fun x => H < x)
  refine ⟨⟨s.huge,b.tiny,t-1,v,wide,large,mem_filter.mpr ⟨mem_insert_self ..,rh⟩,?_,?_,?_,?_⟩⟩
  · intro x hx
    exact ((source x).mp (mem_filter.mp hx).1).elim (fun e => (s.good _ e).2.le) Eq.le
  · intro x hx
    obtain ⟨e,r⟩ := mem_filter.mp hx
    have z := strong _ _ hd (cl e) r
    have eq := A.psucc v
    rw [sub_add_cancel] at eq
    rw [eq] at z
    linarith
  · intro x hx y hy e
    have a := (mem_filter.mp hx).1
    have c := (mem_filter.mp hy).1
    exact (mul_le_mul_of_nonneg_right l (cp _ a)).trans (strong _ _ (cl a) (cl c) e)
  · intro x hx
    have m := (source x).mpr (.inl hx)
    rcases lt_or_ge H x with lt|le
    · exact Or.inl (mem_filter.mpr ⟨m,lt⟩)
    have a : x < H := lt_of_le_of_ne le (by
      intro e; exact (ne_of_lt ((below x m le).strict s.huge (by rwa [e]))) e)
    exact Or.inr ⟨cp _ m,(mul_le_mul_of_nonneg_right l (cp _ m)).trans (strong _ _ (cl m) hd a)⟩

end Scales
end Rank
