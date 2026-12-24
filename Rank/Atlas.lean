import Rank.Absorb
import Blocks.Trailing

/-!
# Source pieces and scales

An atlas is a family of actual key computations at the same depth.
Distinct computations may occur arbitrarily often. Equality of a fixed
standard prefix determines the continuation in the source family alone.
This implies external finiteness of its range of keys.
-/

namespace Rank
open Finset Blocks.Rank Blocks.Plain SIT
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} (G : Grid A)

structure Atlas (P : List Fm) where
  sources : Trail A → Prop
  d : ℕ
  depth : 0 < d
  huge : Unlimited G.L
  page : ∃ j, A.Z j ∧ G.L ≤ 2*j+1 ∧ A.P j ≤ G.R
  from_keys : ∀ c, G.key c ↔ ∃ T, sources T ∧ c = T.final
  exact_depth : ∀ T, sources T → G.L = 16*A.P T.h
  uniform : ∀ T U, sources T → sources U → T.seed d = U.seed d → T.final = U.final
  exports : ∀ T, sources T → T.d 0 = sep →
    ∃ a ∈ P, List.IsPrefix (tag a) (T.seed d)

namespace Atlas

private theorem alphabet : ∃ f : Finset Digit, ∀ i, i ∈ f :=
  ⟨(List.finRange 15).toFinset,fun i => List.mem_toFinset.mpr (List.mem_finRange i)⟩

private theorem words (d : ℕ) :
    ∃ f : Finset (List Digit), ∀ p, p.length = d → p ∈ f := by
  induction d with
  | zero => exact ⟨{[]},fun l h => mem_singleton.mpr (List.length_eq_zero_iff.mp h)⟩
  | succ d ih =>
    obtain ⟨f,g⟩ := ih
    obtain ⟨all,hall⟩ := alphabet
    refine ⟨(all ×ˢ f).image (fun z => z.1 :: z.2),?_⟩
    rintro (_|⟨a,p⟩) e
    · exact (Nat.zero_ne_add_one _ e).elim
    · have ha : a ∈ all := hall a
      have hp : p ∈ f := g p (Nat.succ.inj e)
      exact mem_image_of_mem (fun z : Digit × List Digit => z.1 :: z.2)
        (mem_product.mpr ⟨ha,hp⟩ : (a,p) ∈ all ×ˢ f)

variable {G} {P : List Fm} (L : Atlas G P) {T U : Trail A}

include L in
theorem finite : ∃ s : Finset K, ∀ x, x ∈ s ↔ G.key x := by
  classical
  obtain ⟨s,h⟩ := words L.d
  let q := fun p => ∃ T, L.sources T ∧ T.seed L.d = p
  let k := fun p => Classical.epsilon (fun z : K =>
    ∃ T, L.sources T ∧ T.seed L.d = p ∧ T.final = z)
  have good (p) (a : q p) : ∃ T, L.sources T ∧ T.seed L.d = p ∧ T.final = k p := by
    obtain ⟨T,f,e⟩ := a
    exact Classical.epsilon_spec (p := fun z : K =>
      ∃ T, L.sources T ∧ T.seed L.d = p ∧ T.final = z) ⟨_,T,f,e,rfl⟩
  refine ⟨(s.filter q).image k,?_⟩
  intro x
  rw [L.from_keys]
  constructor
  · intro e
    obtain ⟨p,c,rfl⟩ := mem_image.mp e
    obtain ⟨T,f,_,d⟩ := good _ (mem_filter.mp c).2
    exact ⟨T,f,d.symm⟩
  rintro ⟨T,f,rfl⟩
  have a : q (T.seed L.d) := ⟨T,f,rfl⟩
  obtain ⟨U,u,v,z⟩ := good _ a
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h _ (T.seed_length _),a⟩,
    z.symm.trans (L.uniform U T u f v)⟩

theorem sized (s : L.sources T) : Trail.Sized G T :=
  ⟨16,by rw [Nat.cast_ofNat,L.exact_depth T s]⟩

theorem top (s : L.sources T) : G.Beyond T.final G.R := by
  obtain ⟨j,z,w,u⟩ := L.page
  exact Trail.depth_top j z w u 0 (by rw [Nat.cast_zero,add_zero,L.exact_depth T s]) (L.sized s)

theorem less (s : L.sources T) : T.final < G.R :=
  (L.top s).strict L.huge T.fp

theorem apart (s : L.sources T) (u : L.sources U) (e : T.final < U.final) :
    G.Beyond T.final U.final := by
  by_contra no
  have f : ¬G.Beyond U.final T.final := fun g => (not_le.mpr e) (g.strict L.huge U.fp).le
  exact (ne_of_lt e) (L.uniform _ _ s u (Trail.seed_force (L.sized s) (L.sized u) no f L.d).2)

include L in
theorem scales : Scales G where
  huge := L.huge
  finite := L.finite
  good := by
    intro x e
    obtain ⟨T,s,rfl⟩ := (L.from_keys _).mp e
    exact ⟨T.fp.le,L.less s⟩
  apart := by
    rintro _ _ (x|rfl) (y|rfl) h
    · obtain ⟨T,s,rfl⟩ := (L.from_keys _).mp x
      obtain ⟨U,u,rfl⟩ := (L.from_keys _).mp y
      exact L.apart s u h
    · obtain ⟨T,s,rfl⟩ := (L.from_keys _).mp x
      exact L.top s
    · obtain ⟨T,s,rfl⟩ := (L.from_keys _).mp y
      exact ((not_le.mpr h) (L.less s).le).elim
    exact (lt_irrefl _ h).elim

end Atlas
end Rank
