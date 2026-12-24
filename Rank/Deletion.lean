import Rank.Remainder

/-!
# Deleting nonstandard blocks and keeping literal premises

A line is indexed by the cut just past its separator. The image of a
line at position i in block (s,t] is f(s)+(i-s). We need a word of the
ambient model printing these lines. Its validity as a proof is derived,
not a premise about the ambient operation of copying intervals.
-/

namespace Rank
open SIT
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {Q : Partition A} {N i x s t : K} {P : List Fm} {f : K → K}

/-- The word predicate includes the primitive syntax checks.
MP and generalization use word codes, in the ambient language. -/
structure Alphabet (K : Type) where
  word : K → K → Prop
  line : K → K → K → Prop
  ax : K → Prop
  imp : K → K → K
  gen : K → K → Prop

namespace Alphabet
variable (U : Alphabet K) {u v y : K}

def assumption (P : List Fm) (x : K) := ∃ a ∈ P, x = ((Words.code a):K)

def Step (seen : K → Prop) (x : K) :=
  U.ax x ∨ (∃ y, seen y ∧ seen (U.imp y x)) ∨ ∃ y, seen y ∧ U.gen y x

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem extend {p r : K → Prop} (e : ∀ y, p y → r y)
    (h : U.Step p x) : U.Step r x := by
  rcases h with a|⟨z,h,g⟩|⟨z,h,g⟩
  · exact .inl a
  · exact .inr (.inl ⟨_,e _ h,e _ g⟩)
  · exact .inr (.inr ⟨_,e _ h,g⟩)

def Prior (P : List Fm) (v i y : K) :=
  assumption P y ∨ ∃ j, j < i ∧ U.line v j y

structure Ordinary (P : List Fm) (v m y : K) : Prop where
  raw : U.word v m
  final : U.line v m y
  valid : ∀ i x, U.line v i x → U.Step (U.Prior P v i) x

def Available (Q : Partition A) (u s i y : K) :=
  (∃ j, s < j ∧ j < i ∧ U.line u j y) ∨ (∃ a b, Q.seg a b y ∧ b ≤ s)

structure Checks (Q : Partition A) (u y : K) : Prop where
  last : ∃ s, Q.seg s Q.total y
  export_at : ∀ s t z, Q.seg s t z → U.line u t z
  valid : ∀ s t z i x, Q.seg s t z → s < i → i ≤ t → U.line u i x →
    U.Step (U.Available Q u s i) x

structure Copy (Q : Partition A) (N : K) (f : K → K) (u v : K) : Prop where
  raw : U.word v (f Q.total)
  keep : ∀ s t z i x, Q.seg s t z → t-s < N → s < i → i ≤ t → U.line u i x →
    U.line v (f s+(i-s)) x
  source : ∀ j x, U.line v j x →
    ∃ s t z i, Q.seg s t z ∧ t-s < N ∧ s < i ∧ i ≤ t ∧ U.line u i x ∧ j = f s+(i-s)

structure Erase (Q : Partition A) (N : K) (f : K → K) : Prop extends Tally Q N f where
  inc : ∀ a b, Q.cut a → Q.cut b → a ≤ b → f a ≤ f b
  exact_at : ∀ s t z, Q.seg s t z → t-s < N → f s+(t-s) = f t

variable {U}

theorem earlier (c : U.Checks Q u y) (g : U.Copy Q N f u v)
    (h : Erase Q N f) (p : Exports Q N P) (l : Q.cut s) (q : s < i)
    (e : ∀ j, s < j → j < i → U.line u j x → U.line v (f s+(j-s)) x)
    (seen : U.Available Q u s i x) : U.Prior P v (f s+(i-s)) x := by
  rcases seen with ⟨j,a,b,w⟩|⟨a,b,w,prev⟩
  · exact .inr ⟨_,by linarith,e _ a b w⟩
  rcases lt_or_ge (b-a) N with sh|lg
  · have inc := h.inc _ _ (Q.ends _ _ _ w).2.1 l prev
    have eq := h.exact_at _ _ _ w sh
    exact .inr ⟨_,by linarith,g.keep a b x b x w sh (Q.ends a b x w).2.2 le_rfl
      (c.export_at a b x w)⟩
  exact .inl (p _ _ _ w lg)

theorem deletion (c : U.Checks Q u y) (g : U.Copy Q N f u v)
    (h : Erase Q N f) (p : Exports Q N P) (outside : ¬assumption P y) :
    U.Ordinary P v (f Q.total) y := by
  refine ⟨g.raw,?_,?_⟩
  · obtain ⟨s,e⟩ := c.last
    have w := lt_of_not_ge (fun l => outside (p _ _ _ e l))
    rw [← h.exact_at _ _ _ e w]
    exact g.keep _ _ _ _ _ e w (Q.ends _ _ _ e).2.2 le_rfl (c.export_at _ _ _ e)
  intro j x r
  obtain ⟨s,t,z,i,e,b,l,a,k,rfl⟩ := g.source _ _ r
  apply U.extend _ (c.valid _ _ _ _ _ e l a k)
  intro x
  exact earlier c g h p (Q.ends _ _ _ e).1 l
    (fun _ r w m => g.keep _ _ _ _ _ e b r (w.le.trans a) m)

end Alphabet
end Rank

