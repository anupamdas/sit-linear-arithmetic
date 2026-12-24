import SIT.FragBussRing

/-!
# The size of a compressed counter and of a bisection trace

All numbers here, except explicit numerals and the exponent in `standardJump`,
are elements of the arbitrary arithmetic model.  The two induction
instances used below are open formulas. The quantity N may itself be
a binary length, so a witness at most N is then sharply bounded.
-/
namespace SIT.Sharp.Budget
open Semantics FragLength FragBuss
noncomputable section

section Arithmetic
variable {D : Type} {M : Str D} (r : RingOps M)
local infixl:70 " *' " => r.mulFn
local infixl:65 " +' " => r.addFn
local notation "e" => r.emb

private theorem rearrange (a b c d : D) :
    a *' b *' (c *' d) = a *' c *' (b *' d) := by
  rw [r.mul_assoc, ← r.mul_assoc b c, r.mul_comm b c, r.mul_assoc c, r.mul_assoc]

def sq (x : D) := x *' x
def fourth (x : D) := sq r (sq r x)

theorem sq_mono {x y : D} (h : M.le x y) : M.le (sq r x) (sq r y) :=
  r.mul_le_mul h h
theorem fourth_mono {x y : D} (h : M.le x y) : M.le (fourth r x) (fourth r y) :=
  sq_mono r (sq_mono r h)

theorem sq_mul (x y : D) : sq r (x *' y) = sq r x *' sq r y :=
  rearrange r _ _ _ _

theorem fourth_mul (x y : D) : fourth r (x *' y) = fourth r x *' fourth r y := by
  rw [fourth, sq_mul, sq_mul, fourth, fourth]

theorem sq_emb (k : Nat) : sq r (e k) = e (k*k) :=
  r.mul_emb _ _

theorem fourth_emb (k : Nat) : fourth r (e k) = e ((k*k)*(k*k)) := by
  rw [fourth,sq_emb,sq_emb]

theorem fourth_step {x : D} (hx : M.le (e 17) x) :
    M.le (fourth r (x +' e 1)) (e 2 *' fourth r x) := by
  have h : M.le (e 8 *' (x +' e 1)) (e 9 *' x) := by
    rw [r.mul_add,r.mul_one,← show e 8 +' e 1 = e 9 from r.add_emb 8 1,
      r.add_mul, r.one_mul]
    exact (r.add_le_left _ _ _).mpr (r.trans ((r.le 8 17).mpr (by decide)) hx)
  have z := fourth_mono r h
  rw [fourth_mul, fourth_mul r (e 9),fourth_emb,fourth_emb] at z
  let c := (8*8)*(8*8)
  have hn : e c ≠ e 0 := fun h => absurd (r.inj h) (by decide)
  apply (r.mul_le_left _ _ _ hn).mp
  apply r.trans z
  rw [← r.mul_assoc, r.mul_emb]
  exact r.mul_le_mul_right _ ((r.le _ _).mpr (by decide))

variable (L : Len r)

/-- Only powers at *standard* exponents occur here. -/
theorem standardJump (k : Nat) : L.Jump (e k) (e (2^k)) := by
  induction k with
  | zero => exact L.jump_zero
  | succ k ih =>
    have h := ih.double
    rw [r.add_emb,r.mul_emb,Nat.mul_comm 2,Nat.pow_succ] at *
    exact h

private theorem fourth_length_base : M.le (L.len (fourth r (e 17))) (e 17) := by
  apply ((standardJump r L 17).boundary _).mp
  rw [fourth_emb]
  exact (r.lt_emb _ _).mpr (by decide)

/-- An open induction instance. For x ≥ 17, the value x⁴ fits in x bits. -/
theorem fourth_length
    (ind : Ind r (fun x => M.le (e 17) x → M.le (L.len (fourth r x)) x))
    {x : D} (hx : M.le (e 17) x) : M.le (L.len (fourth r x)) x := by
  refine ind (fun h => False.elim ((r.lt_emb 0 17).mpr (by decide) h)) ?_ x hx
  intro a ih ha
  by_cases h : M.le (e 17) a
  · have hn : fourth r a ≠ e 0 := by
      have n := (r.one_le_iff _).mp (r.trans ((r.le 1 17).mpr (by decide)) h)
      exact r.mul_ne_zero (r.mul_ne_zero n n) (r.mul_ne_zero n n)
    have z := L.mono (fourth_step r h)
    rw [L.even _ hn] at z
    exact r.trans z ((r.add_le _ _ _).mpr (ih h))
  · rw [r.antisymm (r.discrete h) ha]
    exact fourth_length_base r L
end Arithmetic

section Geometry
variable {D : Type} {M : Str D} (r : RingOps M)
local infixl:70 " *' " => r.mulFn
local infixl:65 " +' " => r.addFn
local notation "e" => r.emb

/-- Locate the block side by one instance of open induction. -/
theorem side {l : D} (hl : r.LT (e 289) l)
    (ind : Ind r (fun x => M.le (e 17) x → r.LT (sq r x) l)) :
    ∃ x, M.le (e 17) x ∧ r.LT (sq r x) l ∧ M.le l (sq r (x +' e 1)) := by
  apply Classical.byContradiction
  intro bad
  have grow : ∀ x, M.le (e 17) x → r.LT (sq r x) l := by
    apply ind
    · intro h
      exact False.elim ((r.lt_emb 0 17).mpr (by decide) h)
    intro x ih hx
    by_cases h : M.le (e 17) x
    · exact fun z => bad ⟨x,h,ih h,z⟩
    rw [r.antisymm (r.discrete h) hx,sq_emb]
    exact hl
  have g := r.lt_of_le_of_lt ((r.le 17 289).mpr (by decide)) hl
  have pl := r.lt_of_le_of_lt (r.least _) g
  exact grow l (r.le_of_lt g) (r.le_mul_of_pos_right l pl)

/-- For a complete block of x⁴ positions, the overhead of a boundary
counter over all l levels of the bisection uses at most 16 x⁴ bits. -/
theorem envelope {l x : D} (h : M.le (e 17) x) (he : M.le l (sq r (x +' e 1))) :
    M.le (sq r l) (e 16 *' fourth r x) := by
  have h' : M.le (x +' e 1) (e 2 *' x) := by
    rw [r.two_mul]
    exact (r.add_le_left _ _ _).mpr (r.trans ((r.le 1 17).mpr (by decide)) h)
  have b := sq_mono r (r.trans he (sq_mono r h'))
  rw [sq_mul,sq_mul,sq_emb,sq_emb] at b
  exact b

end Geometry

variable {D : Type} {R : Ops D} (H : R.Models 0)

/-- A one-position block in the small case, or a four-level tree
with room both for its digits and for all r local prefix counts. -/
structure Block (N b r : D) : Prop where
  pos : R.le R.one b
  fits : R.le b N
  shape : (b = R.one ∧ r = R.one ∧ R.le (R.len N) (H.ring.emb 289)) ∨
    (R.le (H.ring.emb 17) r ∧ b = fourth H.ring r ∧
      ¬ R.le (R.len N) (sq H.ring r) ∧ R.le (R.len b) r)
  density : R.le (sq H.ring (R.len N)) (R.mul (H.ring.emb (289*289)) b)

private def lenFormula : Formula :=
  .imp (.le (.var 1) (.var 0))
    (.le (.len (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))) (.var 0))

theorem quartic {r : D} (h : R.le (H.ring.emb 17) r) :
    R.le (R.len (fourth H.ring r)) r := by
  apply fourth_length H.ring H.lenOps _ h
  refine H.ind_iff lenFormula (by decide) (fun _ => H.ring.emb 17) ?_
  intro x
  simp [lenFormula,Ops.sat,Ops.eval,Semantics.set,fourth,sq,Functional.Ops.graphs]

private def sideFormula : Formula :=
  .imp (.le (.var 1) (.var 0))
    (.neg (.le (.var 2) (.mul (.var 0) (.var 0))))

theorem find_side {l : D} (hl : ¬R.le l (H.ring.emb 289)) :
    ∃ r, R.le (H.ring.emb 17) r ∧ ¬ R.le l (sq H.ring r) ∧ R.le l (sq H.ring (R.succ r)) := by
  suffices he : ∃ r, R.le (H.ring.emb 17) r ∧ ¬ R.le l (sq H.ring r) ∧
      R.le l (sq H.ring (H.ring.addFn r (H.ring.emb 1))) by
    simpa only [Ops.Models.add_eq,Ops.Models.emb_one,Functional.Ops.succ] using he
  apply side H.ring hl
  refine H.ind_iff sideFormula (by decide) (fun i => if i = 1 then H.ring.emb 17 else l) ?_
  intro x
  simp [sideFormula,Ops.sat,Ops.eval,Semantics.set,sq,Functional.Ops.graphs,RingOps.LT]

/-- The model need not satisfy any induction at the first positive level. -/
theorem exists_block (N : D) (hn : N ≠ R.zero) : ∃ b r, Block H N b r := by
  let M := H.ring
  by_cases h : R.le (R.len N) (M.emb 289)
  · refine ⟨R.one,R.one,H.discrete.refl _,H.discrete.one_le hn,Or.inl ⟨rfl,rfl,h⟩,?_⟩
    have b := sq_mono M h
    rw [sq_emb] at b
    rw [H.discrete.mul_one]
    exact b
  obtain ⟨r,hr,lo,hi⟩ := find_side H h
  have hl := quartic H hr
  have hrle : R.le R.one r := by
    rw [← H.emb_one]
    exact H.discrete.trans ((M.le 1 17).mpr (by decide)) hr
  have pr : M.LT (M.emb 0) r := by
    apply (M.pos_iff _).mpr
    apply (M.one_le_iff _).mp
    simpa only [M,Ops.Models.emb_one] using hrle
  have rb : R.le r (sq M r) := M.le_mul_of_pos_right r pr
  have lt : ¬ R.le N (fourth M r) :=
    fun bad => lo (H.discrete.trans (H.len_mono bad) (H.discrete.trans hl rb))
  have hb : R.le (M.emb 1) (fourth M r) := by
    have nz := (M.pos_iff _).mp pr
    exact (M.one_le_iff _).mpr (M.mul_ne_zero (M.mul_ne_zero nz nz) (M.mul_ne_zero nz nz))
  refine ⟨fourth M r,r,?_,M.le_of_lt lt,Or.inr ⟨hr,rfl,lo,hl⟩,?_⟩
  · simpa only [M,Ops.Models.emb_one] using hb
  · have hi' : R.le (R.len N) (sq M (M.addFn r (M.emb 1))) := by
      simpa only [M,Ops.Models.add_eq,Ops.Models.emb_one,Functional.Ops.succ] using hi
    have bound := M.trans (envelope M hr hi') (M.mul_le_mul_right _
      ((M.le 16 (289*289)).mpr (by decide)))
    simpa only [M,Ops.Models.mul_eq] using bound


/-- A packed r-by-r witness is small enough for a sharp quantifier.
In this statement N will be instantiated with the length of a parameter. -/
theorem field_small (H : R.Models 0) {N r w k : D} (hk : R.le k r)
    (hw : R.le (R.len w) (R.mul k r)) (hs : ¬ R.le (R.len N) (R.mul r r)) :
    ¬ R.le N w :=
  fun h => hs (H.discrete.trans (H.len_mono h) (H.discrete.trans hw (H.discrete.mul_mono r hk)))

/-- Bit size of a square of length-sized fields. -/
theorem square (N : D) :
    R.le (R.mul (R.len N) (R.len N)) (R.mul (H.ring.emb (289*289)) N) := by
  by_cases h : N = R.zero
  · rw [h,H.len_zero,H.discrete.mul_zero,H.discrete.mul_zero]
    exact H.discrete.refl _
  obtain ⟨b,r,g⟩ := exists_block H N h
  have z := H.ring.mul_le_mul_left (H.ring.emb (289*289)) g.fits
  rw [Ops.Models.mul_eq,Ops.Models.mul_eq] at z
  have h' := H.ring.trans g.density z
  simpa only [sq,Ops.Models.mul_eq] using h'

variable {H} {N b r J : D}

/-- J boundary fields of width |N| can be repeated |N| times. -/
theorem Block.compress (g : Block H N b r) (hJ : R.le (R.mul J b) N) :
    R.le (R.mul (R.mul J (R.len N)) (R.len N)) (R.mul (H.ring.emb (289*289)) N) := by
  have u := H.ring.mul_le_mul_left J g.density
  have v := H.ring.mul_le_mul_left (H.ring.emb (289*289)) hJ
  simp only [sq,Ops.Models.mul_eq] at u v
  rw [H.discrete.mul_assoc]
  apply H.discrete.trans u
  rw [← H.discrete.mul_assoc,H.discrete.mul_comm J, H.discrete.mul_assoc]
  exact v

/-- One round consists of `copies` boundary tables and `meta` extra
fields of the same width to record endpoints, branch flags, etc.
This is a bound on *all* rounds as a single contiguous bit string. -/
theorem Block.trace (g : Block H N b r) (hJ : R.le (R.mul J b) N)
    (copies meta : Nat) :
    let l := R.len N
    let h := H.ring.emb
    R.le (R.mul (R.add (R.mul (h copies) (R.mul J l)) (R.mul (h meta) l)) l)
      (R.mul (h ((copies + meta)*(289*289))) N) := by
  dsimp only
  have u := H.ring.mul_le_mul_left (H.ring.emb copies) (g.compress hJ)
  have v := H.ring.mul_le_mul_left (H.ring.emb meta) (square H N)
  simp only [Ops.Models.mul_eq] at u v
  have addmul (x y z : D) : R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
    simpa only [Ops.Models.mul_eq,Ops.Models.add_eq] using H.ring.add_mul x y z
  rw [addmul,H.discrete.mul_assoc,H.discrete.mul_assoc (H.ring.emb meta)]
  have uv := H.ring.add_le_add u v
  rw [Ops.Models.add_eq,Ops.Models.add_eq] at uv
  apply H.discrete.trans uv
  rw [← addmul, ← H.discrete.mul_assoc]
  have he := H.ring.add_emb copies meta
  rw [Ops.Models.add_eq] at he
  have hm := H.ring.mul_emb (copies + meta) (289*289)
  rw [Ops.Models.mul_eq] at hm
  rw [he,hm]
  exact H.discrete.refl _

/-- The unary name grid with room for row zero. L = max(|i|,|j|)
and N = i+j suffice, even though the row count may be nonstandard. -/
theorem nameGrid (H : R.Models 0) {L N : D} (h : R.le L (R.len N)) :
    R.le (R.mul (R.succ L) (R.succ L)) (R.mul (H.ring.emb (4*(289*289))) (R.succ N)) := by
  have nn : R.le (R.len N) (R.len (R.succ N)) :=
    H.len_mono ((H.discrete.le_iff _ _).mpr ⟨_,rfl⟩)
  have po : R.le R.one (R.len (R.succ N)) := by
    have z := H.len_mono (H.discrete.one_le (H.discrete.succ_ne_zero N))
    rwa [H.len_one] at z
  have e := H.ring.add_le_add (H.discrete.trans h nn) po
  rw [← H.ring.two_mul] at e
  have u := sq_mono H.ring e
  rw [sq_mul,sq_emb] at u
  have v := H.ring.mul_le_mul_left (H.ring.emb (2*2)) (square H (R.succ N))
  rw [← H.mul_eq (H.ring.emb (289*289)),← H.ring.mul_assoc (H.ring.emb (2*2))
      (H.ring.emb (289*289)), H.ring.mul_emb] at v
  simp only [sq,Ops.Models.mul_eq,Ops.Models.add_eq] at u v
  exact H.discrete.trans u v

end
end SIT.Sharp.Budget
