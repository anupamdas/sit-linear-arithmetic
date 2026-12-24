import SIT.FragWordPower

/-!
# Proof streams from the weak induction fragment

The stream uses the existing type `RingOps.Word`, separation by digit 13,
and the very same raw concatenation operation as `WordModel`. All
existence arguments use `Weak` alone. When full induction is available,
the two streams agree definitionally.
-/
namespace SIT.FragWord
open Semantics RingOps
variable {D : Type} {M : Str D}

/-- Algebraic hypotheses for the word stream.  These follow either from
bounded existential induction, or directly from MSP at level zero. -/
structure Laws (M : Str D) : Prop where
  mul (R : RingOps M) {x y : D} : R.Radix x → R.Radix y → R.Radix (R.mulFn x y)
  split (R : RingOps M) {x y : D} :
    R.Radix x → R.Radix y → M.le x y → ∃ q, R.Radix q ∧ R.mulFn x q = y
  block (R : RingOps M) {s t a : D} :
    R.Radix s → R.LT a (R.mulFn s t) → ∃ b c, R.LT b s ∧ R.LT c t ∧ a = R.block s b c

theorem Weak.laws (ind : Weak M) : Laws M where
  mul R := radix_mul R ind
  split R := radix_split R ind
  block R _ _ _ hs := block_split R ind hs.1.1

instance : Coe (Weak M) (Laws M) := ⟨Weak.laws⟩

theorem Laws.gap (ind : Laws M) (R : RingOps M) : FragScale.Gap R := by
  intro s t hs ht lt
  obtain ⟨q,_,eq⟩ := ind.split R hs ht (R.le_of_lt lt)
  have h : R.LT (R.emb 1) q := (R.mul_lt_left _ _ s hs.1.1).mp (by rwa [R.mul_one,eq])
  have le := R.mul_le_mul_left s ((R.lt_iff _ _).mp h)
  rwa [R.mul_add, R.mul_one, eq] at le

namespace Word
variable {R : RingOps M}
variable (ind : Laws M)

def cat (a b : R.Word) : R.Word :=
  ⟨R.mulFn a.scale b.scale, R.block a.scale a.raw b.raw,
    ind.mul R a.radix b.radix, R.block_lt a.small b.small⟩

theorem cat_assoc (a b c : R.Word) :
    cat ind (cat ind a b) c = cat ind a (cat ind b c) :=
  RingOps.Word.ext (R.mul_assoc _ _ _) (R.block_assoc _ _ _ _ _)

theorem empty_cat (a : R.Word) : cat ind (RingOps.Word.empty R) a = a := by
  refine RingOps.Word.ext (R.one_mul _) ?_
  change R.block (R.emb 1) (R.emb 0) a.raw = a.raw
  rw [block, R.one_mul, R.zero_add]

theorem cat_empty (a : R.Word) : cat ind a (RingOps.Word.empty R) = a := by
  refine RingOps.Word.ext (R.mul_one _) ?_
  change R.block a.scale a.raw (R.emb 0) = a.raw
  rw [block, R.mul_zero, R.add_zero]


/-- A cut at a fixed scale determines both pieces uniquely. -/
theorem same_cut {a b c d : R.Word} (h : cat ind a b = cat ind c d)
    (hs : a.scale = c.scale) : a = c ∧ b = d := by
  have h₁ : R.mulFn a.scale b.scale = R.mulFn c.scale d.scale := congrArg RingOps.Word.scale h
  have h₂ : R.block a.scale a.raw b.raw = R.block c.scale c.raw d.raw := congrArg RingOps.Word.raw h
  have hc := c.small
  rw [← hs] at h₁ h₂ hc
  obtain ⟨h₃, h₄⟩ := R.block_unique a.small hc h₂
  exact ⟨RingOps.Word.ext hs h₃, RingOps.Word.ext (R.mul_left_cancel a.scale_ne h₁) h₄⟩

theorem left_cancel {a b c : R.Word} (h : cat ind a b = cat ind a c) : b = c :=
  (same_cut ind h rfl).2

theorem right_cancel {a b c : R.Word} (h : cat ind a c = cat ind b c) : a = b := by
  have hs : R.mulFn a.scale c.scale = R.mulFn b.scale c.scale := congrArg RingOps.Word.scale h
  exact (same_cut ind h (R.mul_cancel c.scale_ne hs)).1

theorem cat_eq_empty {a b : R.Word} (h : cat ind a b = RingOps.Word.empty R) :
    a = RingOps.Word.empty R ∧ b = RingOps.Word.empty R := by
  have hs : R.mulFn a.scale b.scale = R.emb 1 := congrArg RingOps.Word.scale h
  exact ⟨(RingOps.Word.eq_empty a).mpr ((R.dvd_one_iff _).mp ⟨b.scale, hs⟩),
    (RingOps.Word.eq_empty b).mpr ((R.dvd_one_iff _).mp ⟨a.scale, (R.mul_comm _ _).trans hs⟩)⟩

theorem cat_eq_sep {a b : R.Word} (h : cat ind a b = RingOps.Word.sep R) :
    a = RingOps.Word.empty R ∨ b = RingOps.Word.empty R := by
  rw [RingOps.Word.eq_empty, RingOps.Word.eq_empty]
  by_cases ha : a.scale = R.emb 1
  · exact Or.inl ha
  by_cases hb : b.scale = R.emb 1
  · exact Or.inr hb
  have hs : R.mulFn a.scale b.scale = R.emb 16 := congrArg RingOps.Word.scale h
  have hl := R.mul_le_mul (R.radix_least a.radix ha) (R.radix_least b.radix hb)
  rw [R.mul_emb, hs] at hl
  exact False.elim (absurd ((R.le _ _).mp hl) (by decide))


/-- Split a word at the scale of a proposed prefix. The relation
between the scales gives an exact high scale for the second piece. -/
theorem split_at {a c : R.Word} (hle : M.le a.scale c.scale) :
    ∃ p u : R.Word, c = cat ind p u ∧ a.scale = p.scale := by
  obtain ⟨t, ht, he⟩ := ind.split R a.radix c.radix hle
  have hc := c.small
  rw [← he] at hc
  obtain ⟨x, y, hx, hy, hw⟩ := ind.block R a.radix hc
  exact ⟨⟨a.scale, x, a.radix, hx⟩, ⟨t, y, ht, hy⟩, RingOps.Word.ext he.symm hw, rfl⟩

theorem compare_le {a b c d : R.Word} (h : cat ind a b = cat ind c d)
    (hle : M.le a.scale c.scale) : ∃ u, c = cat ind a u ∧ b = cat ind u d := by
  obtain ⟨p,u,hc,hs⟩ := split_at ind hle
  rw [hc, cat_assoc] at h
  obtain ⟨rfl,hb⟩ := same_cut ind h hs
  exact ⟨u,hc,hb⟩

theorem compare {a b c d : R.Word} (h : cat ind a b = cat ind c d) :
    (∃ u, c = cat ind a u ∧ b = cat ind u d) ∨
    (∃ u, a = cat ind c u ∧ d = cat ind u b) :=
  (R.total a.scale c.scale).imp (compare_le ind h) (compare_le ind h.symm)


section Injectivity
include ind

theorem code_lt_of_scale_lt {a b : R.Word} (hlt : R.LT a.scale b.scale) :
    R.LT a.code b.code := by
  have gap := ind.gap R
  exact R.lt_of_lt_of_le a.code_lt_twice (R.trans (gap _ _ a.radix b.radix hlt) b.scale_le_code)

theorem code_inj {a b : R.Word} (h : a.code = b.code) : a = b :=
  (FragScale.code_injective_iff R).mpr (ind.gap R) a b h

end Injectivity

theorem cat_code (a b : R.Word) :
    (cat ind a b).code = R.block a.scale a.raw b.code := by
  change R.addFn (R.addFn a.raw (R.mulFn a.scale b.raw)) (R.mulFn a.scale b.scale) =
    R.addFn a.raw (R.mulFn a.scale (R.addFn b.raw b.scale))
  rw [R.add_assoc, R.mul_add]

theorem cat_code_eq (a b : R.Word) :
    R.addFn (cat ind a b).code a.scale = R.addFn a.code (R.mulFn a.scale b.code) := by
  rw [cat_code, block, R.add_assoc, R.add_comm _ a.scale, ← R.add_assoc]
  rfl

theorem cat_code_le (a b : R.Word) :
    M.le (cat ind a b).code (R.mulFn a.code b.code) := by
  rw [cat_code, block]
  change M.le _ (R.mulFn (R.addFn a.raw a.scale) b.code)
  rw [R.add_mul, R.add_le]
  exact R.le_mul_of_pos_right _ b.code_pos

theorem left_le_cat_code (a b : R.Word) :
    M.le a.code (cat ind a b).code := by
  rw [cat_code, block]
  exact R.add_le_add (R.refl _) (R.le_mul_of_pos_right _ b.code_pos)

theorem right_le_cat_code (a b : R.Word) :
    M.le b.code (cat ind a b).code := by
  rw [cat_code, block]
  exact R.trans (R.le_mul_of_pos_left _ ((R.pos_iff _).mpr a.scale_ne))
    (R.le_add_left _ _)

theorem left_lt_cat_code (a b : R.Word) (hb : b ≠ RingOps.Word.empty R) :
    R.LT a.code (cat ind a b).code := by
  apply R.lt_of_le_of_ne (left_le_cat_code ind a b)
  intro h
  exact hb (left_cancel ind ((code_inj ind h).symm.trans (cat_empty ind a).symm))

theorem right_lt_cat_code (a b : R.Word) (ha : a ≠ RingOps.Word.empty R) :
    R.LT b.code (cat ind a b).code := by
  apply R.lt_of_le_of_ne (right_le_cat_code ind a b)
  intro h
  exact ha (right_cancel ind ((code_inj ind h).symm.trans (empty_cat ind b).symm))

end Word

/-- A stream of words at arbitrary model scales, including all nonstandard scales. -/
def stream (R : RingOps M) (ind : Laws M) : Lines.Stream R.Word where
  cat := Word.cat ind
  empty := RingOps.Word.empty R
  sep := RingOps.Word.sep R
  assoc := Word.cat_assoc ind
  leftId := Word.empty_cat ind
  rightId := Word.cat_empty ind
  leftCancel := Word.left_cancel ind
  rightCancel := Word.right_cancel ind
  unit := Word.cat_eq_empty ind
  nonempty := RingOps.Word.sep_ne_empty R
  prime := Word.cat_eq_sep ind
  compare := Word.compare ind

theorem stream_eq_full (R : RingOps M) (full : M.Induction) :
    stream R (of_full full) = R.stream full := rfl

end SIT.FragWord

