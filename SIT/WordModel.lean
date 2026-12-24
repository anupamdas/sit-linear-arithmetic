import SIT.Radix
import SIT.Blocks
import SIT.Lines

/-!
# Packed words inside a model of bounded arithmetic

The scale is the place of the sentinel digit. The raw payload is strictly
smaller than that scale. The words may have nonstandard size. All splitting
and comparison arguments below use only arithmetic in the model.
-/

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D}

/-- A radix block with one sentinel at its high end. -/
structure Word (R : RingOps M) where
  scale : D
  raw : D
  radix : R.Radix scale
  small : R.LT raw scale

namespace Word

variable {R : RingOps M}

def code (a : R.Word) : D := R.addFn a.raw a.scale

@[ext] theorem ext {a b : R.Word} (hs : a.scale = b.scale) (hr : a.raw = b.raw) : a = b := by
  cases a
  cases b
  simp_all

theorem scale_ne (a : R.Word) : a.scale ≠ R.emb 0 := a.radix.1.1


def empty (R : RingOps M) : R.Word :=
  ⟨R.emb 1, R.emb 0, R.radix_one, R.one_pos⟩

def sep (R : RingOps M) : R.Word :=
  ⟨R.emb 16, R.emb 13,
    (R.radix_standard _).mpr ((StringArithmetic.pow16_iff _).mpr ⟨1,rfl⟩),
    (R.lt_emb _ _).mpr (by decide)⟩

theorem eq_empty (a : R.Word) : a = empty R ↔ a.scale = R.emb 1 := by
  constructor
  · rintro rfl; rfl
  · intro hs
    apply ext hs
    have hr := a.small
    rw [hs, ← R.zero_add (R.emb 1), R.lt_succ_iff] at hr
    exact (R.le_zero_iff _).mp hr

theorem sep_ne_empty (R : RingOps M) : sep R ≠ empty R := by
  intro h
  have he : R.emb 16 = R.emb 1 := (eq_empty _).mp h
  exact absurd (R.inj he) (by decide)

theorem scale_le_code (a : R.Word) : M.le a.scale a.code :=
  R.le_add_left _ _

theorem code_lt_twice (a : R.Word) : R.LT a.code (R.addFn a.scale a.scale) :=
  (R.add_lt _ _ _).mpr a.small

theorem code_pos (a : R.Word) : R.LT (R.emb 0) a.code :=
  R.lt_of_lt_of_le ((R.pos_iff _).mpr a.scale_ne) a.scale_le_code

variable (ind : M.Induction)

def cat (a b : R.Word) : R.Word :=
  ⟨R.mulFn a.scale b.scale, R.block a.scale a.raw b.raw,
    R.radix_mul ind a.radix b.radix, R.block_lt a.small b.small⟩

theorem cat_assoc (a b c : R.Word) :
    cat ind (cat ind a b) c = cat ind a (cat ind b c) :=
  ext (R.mul_assoc _ _ _) (R.block_assoc _ _ _ _ _)

theorem empty_cat (a : R.Word) : cat ind (empty R) a = a := by
  refine ext (R.one_mul _) ?_
  change R.block (R.emb 1) (R.emb 0) a.raw = a.raw
  rw [block, R.one_mul, R.zero_add]

theorem cat_empty (a : R.Word) : cat ind a (empty R) = a := by
  refine ext (R.mul_one _) ?_
  change R.block a.scale a.raw (R.emb 0) = a.raw
  rw [block, R.mul_zero, R.add_zero]


/-- A cut at a fixed scale determines both pieces uniquely. -/
theorem same_cut {a b c d : R.Word} (h : cat ind a b = cat ind c d)
    (hs : a.scale = c.scale) : a = c ∧ b = d := by
  have h₁ : R.mulFn a.scale b.scale = R.mulFn c.scale d.scale := congrArg scale h
  have h₂ : R.block a.scale a.raw b.raw = R.block c.scale c.raw d.raw := congrArg raw h
  have hc := c.small
  rw [← hs] at h₁ h₂ hc
  obtain ⟨h₃, h₄⟩ := R.block_unique a.small hc h₂
  exact ⟨ext hs h₃, ext (R.mul_left_cancel a.scale_ne h₁) h₄⟩

theorem left_cancel {a b c : R.Word} (h : cat ind a b = cat ind a c) : b = c :=
  (same_cut ind h rfl).2

theorem right_cancel {a b c : R.Word} (h : cat ind a c = cat ind b c) : a = b := by
  have hs : R.mulFn a.scale c.scale = R.mulFn b.scale c.scale := congrArg scale h
  exact (same_cut ind h (R.mul_cancel c.scale_ne hs)).1

theorem cat_eq_empty {a b : R.Word} (h : cat ind a b = empty R) :
    a = empty R ∧ b = empty R := by
  have hs : R.mulFn a.scale b.scale = R.emb 1 := congrArg scale h
  exact ⟨(eq_empty a).mpr ((R.dvd_one_iff _).mp ⟨b.scale, hs⟩),
    (eq_empty b).mpr ((R.dvd_one_iff _).mp ⟨a.scale, (R.mul_comm _ _).trans hs⟩)⟩

theorem cat_eq_sep {a b : R.Word} (h : cat ind a b = sep R) :
    a = empty R ∨ b = empty R := by
  rw [eq_empty, eq_empty]
  by_cases ha : a.scale = R.emb 1
  · exact Or.inl ha
  by_cases hb : b.scale = R.emb 1
  · exact Or.inr hb
  have hs : R.mulFn a.scale b.scale = R.emb 16 := congrArg scale h
  have hl := R.mul_le_mul (R.radix_least a.radix ha) (R.radix_least b.radix hb)
  rw [R.mul_emb, hs] at hl
  exact False.elim (absurd ((R.le _ _).mp hl) (by decide))


/-- Split a word at the scale of a proposed prefix. The relation
between the scales gives an exact high scale for the second piece. -/
theorem split_at {a c : R.Word} (hle : M.le a.scale c.scale) :
    ∃ p u : R.Word, c = cat ind p u ∧ a.scale = p.scale := by
  obtain ⟨t, ht, he⟩ := R.radix_split ind a.radix c.radix hle
  have hc := c.small
  rw [← he] at hc
  obtain ⟨x, y, hx, hy, hw⟩ := R.block_split ind a.scale_ne hc
  exact ⟨⟨a.scale, x, a.radix, hx⟩, ⟨t, y, ht, hy⟩, ext he.symm hw, rfl⟩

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
  obtain ⟨q, hq, e⟩ := R.radix_split ind a.radix b.radix (R.le_of_lt hlt)
  have hn : q ≠ R.emb 1 := by
    intro h
    rw [h, R.mul_one] at e
    exact (R.ne_of_lt hlt) e
  have h2 := R.trans ((R.le 2 16).mpr (by decide)) (R.radix_least hq hn)
  have h := R.mul_le_mul_left a.scale h2
  rw [R.mul_two, e] at h
  exact R.lt_of_lt_of_le a.code_lt_twice (R.trans h b.scale_le_code)

/-- The sentinel interval determines the scale, hence also the raw payload. -/
theorem code_inj {a b : R.Word} (h : a.code = b.code) : a = b := by
  have hs : a.scale = b.scale := by
    apply R.antisymm
    · exact R.le_of_not_lt (fun lt => R.ne_of_lt (code_lt_of_scale_lt ind
        (a := b) (b := a) lt) h.symm)
    · exact R.le_of_not_lt (fun lt => R.ne_of_lt (code_lt_of_scale_lt ind
        (a := a) (b := b) lt) h)
  unfold code at h
  rw [hs] at h
  exact ext hs (R.add_cancel h)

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

theorem left_lt_cat_code (a b : R.Word) (hb : b ≠ empty R) :
    R.LT a.code (cat ind a b).code := by
  apply R.lt_of_le_of_ne (left_le_cat_code ind a b)
  intro h
  exact hb (left_cancel ind ((code_inj ind h).symm.trans (cat_empty ind a).symm))

theorem right_lt_cat_code (a b : R.Word) (ha : a ≠ empty R) :
    R.LT b.code (cat ind a b).code := by
  apply R.lt_of_le_of_ne (right_le_cat_code ind a b)
  intro h
  exact ha (right_cancel ind ((code_inj ind h).symm.trans (empty_cat ind b).symm))

end Word

/-- A stream of words at arbitrary model scales, including all nonstandard scales. -/
def stream (R : RingOps M) (ind : M.Induction) : Lines.Stream R.Word where
  cat := Word.cat ind
  empty := Word.empty R
  sep := Word.sep R
  assoc := Word.cat_assoc ind
  leftId := Word.empty_cat ind
  rightId := Word.cat_empty ind
  leftCancel := Word.left_cancel ind
  rightCancel := Word.right_cancel ind
  unit := Word.cat_eq_empty ind
  nonempty := Word.sep_ne_empty R
  prime := Word.cat_eq_sep ind
  compare := Word.compare ind

end SIT.Semantics.RingOps

