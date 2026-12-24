/-!
# An occurrence test for sharp matrix admission

For each forbidden occurrence below the root, find a recognised binder
under the same root whose *guard* contains that occurrence. Intervals
distinguish equal words printed at different positions. The test has
fixed quantifier depth and uses no recursive array of ranks.

The following laws need only local decompositions of the occurrence
sets. They apply also when the sets and the order of positions belong
to a nonstandard model. No induction over occurrences is used.
-/
namespace SIT.Sharp

/-- In a parsed word, the carrier indexes occurrences, `part i j` says
that the interval of i lies inside j, `bad` detects a forbidden root and
`skip j k` identifies the exact guard of a recognised binder. -/
structure Intervals (I : Type) where
  part : I → I → Prop
  bad : I → Prop
  skip : I → I → Prop
  self : ∀ i, part i i
  trans : ∀ {i j k}, part i j → part j k → part i k
  proper : ∀ {i j}, skip i j → part j i ∧ ¬part i j
  unique : ∀ {i j k}, skip i j → skip i k → j = k

namespace Intervals
variable {I : Type} (s : Intervals I)

def pass (a : I) : Prop :=
  ∀ i, s.part i a → s.bad i → ∃ j k, s.part j a ∧ s.skip j k ∧ s.part i k

def plain (a : I) : Prop := ¬s.bad a ∧ ∀ k, ¬s.skip a k

def unary (a b : I) : Prop :=
  ∀ i, s.part i a ↔ i = a ∨ s.part i b

structure Pair (a b c : I) : Prop where
  split : ∀ i, s.part i a ↔ i = a ∨ s.part i b ∨ s.part i c
  disjoint : ∀ {i}, s.part i b → s.part i c → False

variable {s} {a b c d g : I}

theorem root (h : s.pass a) : ¬s.bad a := by
  intro ha
  obtain ⟨_,_,hj,sk,ha'⟩ := h a (s.self _) ha
  exact (s.proper sk).2 (s.trans hj ha')

theorem leaf (e : ∀ i, s.part i a → i = a) : s.pass a ↔ ¬s.bad a := by
  refine ⟨root,?_⟩
  intro h i hi u
  exact (h (e i hi ▸ u)).elim

theorem one (ok : s.plain a) (e : s.unary a b) : s.pass a ↔ s.pass b := by
  constructor
  · intro h i hi u
    obtain ⟨j,k,hj,r,q⟩ := h i ((e i).mpr (.inr hi)) u
    rcases (e j).mp hj with rfl|v
    · exact (ok.2 k r).elim
    · exact ⟨j,k,v,r,q⟩
  · intro h i hi u
    rcases (e i).mp hi with rfl|w
    · exact (ok.1 u).elim
    obtain ⟨j,k,hj,r,q⟩ := h i w u
    exact ⟨j,k,(e j).mpr (.inr hj),r,q⟩

theorem two (ok : s.plain a) (e : s.Pair a b c) :
    s.pass a ↔ s.pass b ∧ s.pass c := by
  constructor
  · intro h
    constructor
    · intro i hi u
      obtain ⟨j,k,hj,r,q⟩ := h i ((e.split i).mpr (.inr (.inl hi))) u
      rcases (e.split j).mp hj with rfl|v|v
      · exact (ok.2 k r).elim
      · exact ⟨j,k,v,r,q⟩
      · exact (e.disjoint hi (s.trans q (s.trans (s.proper r).1 v))).elim
    · intro i hi u
      obtain ⟨j,k,hj,r,q⟩ := h i ((e.split i).mpr (.inr (.inr hi))) u
      rcases (e.split j).mp hj with rfl|v|v
      · exact (ok.2 k r).elim
      · exact (e.disjoint (s.trans q (s.trans (s.proper r).1 v)) hi).elim
      · exact ⟨j,k,v,r,q⟩
  · rintro ⟨h,k⟩ i hi u
    rcases (e.split i).mp hi with rfl|v|v
    · exact (ok.1 u).elim
    · obtain ⟨j,l,hj,r,q⟩ := h i v u
      exact ⟨j,l,(e.split j).mpr (.inr (.inl hj)),r,q⟩
    · obtain ⟨j,l,hj,r,q⟩ := k i v u
      exact ⟨j,l,(e.split j).mpr (.inr (.inr hj)),r,q⟩

/-- In a binder a whose body b is a guard implication g → d, exactly
the consequent d remains to be checked. In particular, a guard cannot
hide a forbidden occurrence in the consequent. -/
theorem bind (ok : ¬s.bad a) (sk : s.skip a g) (plain : s.plain b)
    (u : s.unary a b) (e : s.Pair b g d) : s.pass a ↔ s.pass d := by
  have sub (i) (h : s.part i d) : s.part i a :=
    (u i).mpr (.inr ((e.split i).mpr (.inr (.inr h))))
  constructor
  · intro h i hi z
    obtain ⟨j,k,hj,r,q⟩ := h i (sub i hi) z
    rcases (u j).mp hj with rfl|v
    · obtain rfl := s.unique sk r
      exact (e.disjoint q hi).elim
    rcases (e.split j).mp v with rfl|v|v
    · exact (plain.2 k r).elim
    · exact (e.disjoint (s.trans q (s.trans (s.proper r).1 v)) hi).elim
    · exact ⟨j,k,v,r,q⟩
  · intro h i hi z
    rcases (u i).mp hi with rfl|v
    · exact (ok z).elim
    rcases (e.split i).mp v with rfl|v|v
    · exact (plain.1 z).elim
    · exact ⟨a,g,s.self _,sk,v⟩
    · obtain ⟨j,k,hj,r,q⟩ := h i v z
      exact ⟨j,k,sub j hj,r,q⟩

end Intervals
end SIT.Sharp
