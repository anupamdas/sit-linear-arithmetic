import SIT.Semiring

/-!
# Discrete order in every model of the arithmetic base

Strict order is the negation of reversed weak order. The proofs below use
only the ordered semiring laws of the finite base, with no induction in the
model. All operations are the ones selected from the relational graphs.
-/

namespace SIT.Semantics.RingOps

variable {D : Type} {M : Str D} (r : RingOps M) {x y z w : D}

def LT (_ : RingOps M) (x y : D) : Prop := ¬ M.le y x

include r

/-! ## Weak order and arithmetic identities -/

theorem add_emb (i j : Nat) : r.addFn (r.emb i) (r.emb j) = r.emb (i + j) :=
  (r.add_iff _ _ _).mp ((r.add _ _ _).mpr rfl)

theorem mul_emb (i j : Nat) : r.mulFn (r.emb i) (r.emb j) = r.emb (i * j) :=
  (r.mul_iff _ _ _).mp ((r.mul _ _ _).mpr rfl)

theorem zero_add (x : D) : r.addFn (r.emb 0) x = x := by
  rw [r.add_comm, r.add_zero]

theorem zero_mul (x : D) : r.mulFn (r.emb 0) x = r.emb 0 := by
  rw [r.mul_comm, r.mul_zero]

theorem one_mul (x : D) : r.mulFn (r.emb 1) x = x := by
  rw [r.mul_comm, r.mul_one]

theorem add_mul (x y z : D) :
    r.mulFn (r.addFn x y) z = r.addFn (r.mulFn x z) (r.mulFn y z) := by
  rw [r.mul_comm, r.mul_add, r.mul_comm z x, r.mul_comm z y]

theorem two_mul (x : D) : r.mulFn (r.emb 2) x = r.addFn x x := by
  rw [← show r.addFn (r.emb 1) (r.emb 1) = r.emb 2 from r.add_emb 1 1,
    r.add_mul, r.one_mul]

theorem mul_two (x : D) : r.mulFn x (r.emb 2) = r.addFn x x := by
  rw [r.mul_comm, r.two_mul]

theorem trans (h : M.le x y) (k : M.le y z) : M.le x z := by
  obtain ⟨u, rfl⟩ := (r.le_iff _ _).mp h
  obtain ⟨v, rfl⟩ := (r.le_iff _ _).mp k
  exact (r.le_iff _ _).mpr ⟨r.addFn u v, (r.add_assoc _ _ _).symm⟩

theorem le_add_right (x y : D) : M.le x (r.addFn x y) :=
  (r.le_iff _ _).mpr ⟨y, rfl⟩

theorem le_add_left (x y : D) : M.le x (r.addFn y x) := by
  rw [r.add_comm]
  exact r.le_add_right _ _

theorem total (x y : D) : M.le x y ∨ M.le y x := by
  by_cases h : M.le x y
  · exact Or.inl h
  · exact Or.inr (r.trans (r.le_add_right _ _) (r.discrete h))

theorem le_zero_iff (x : D) : M.le x (r.emb 0) ↔ x = r.emb 0 :=
  ⟨fun h => r.antisymm h (r.least _), by rintro rfl; exact r.refl _⟩

theorem add_le_left (x y z : D) :
    M.le (r.addFn z x) (r.addFn z y) ↔ M.le x y := by
  rw [r.add_comm z x, r.add_comm z y, r.add_le]

theorem add_le_add (h : M.le x y) (k : M.le z w) :
    M.le (r.addFn x z) (r.addFn y w) :=
  r.trans ((r.add_le _ _ _).mpr h) ((r.add_le_left _ _ _).mpr k)

theorem add_cancel (h : r.addFn x z = r.addFn y z) : x = y := by
  apply r.antisymm
  · exact (r.add_le _ _ z).mp (by rw [h]; exact r.refl _)
  · exact (r.add_le _ _ z).mp (by rw [h]; exact r.refl _)

theorem add_left_cancel (h : r.addFn z x = r.addFn z y) : x = y := by
  rw [r.add_comm z x, r.add_comm z y] at h
  exact r.add_cancel h

/-! ## Strict order -/

theorem le_of_lt (h : r.LT x y) : M.le x y := (r.total x y).resolve_right h

theorem lt_irrefl (x : D) : ¬ r.LT x x := fun h => h (r.refl x)

theorem ne_of_lt (h : r.LT x y) : x ≠ y := by
  rintro rfl
  exact r.lt_irrefl _ h

theorem lt_of_le_of_ne (h : M.le x y) (hne : x ≠ y) : r.LT x y :=
  fun k => hne (r.antisymm h k)

theorem lt_or_eq_of_le (h : M.le x y) : r.LT x y ∨ x = y := by
  by_cases he : x = y
  · exact Or.inr he
  · exact Or.inl (r.lt_of_le_of_ne h he)

theorem lt_of_lt_of_le (h : r.LT x y) (k : M.le y z) : r.LT x z :=
  fun t => h (r.trans k t)

theorem lt_of_le_of_lt (h : M.le x y) (k : r.LT y z) : r.LT x z :=
  fun t => k (r.trans t h)

theorem lt_trans (h : r.LT x y) (k : r.LT y z) : r.LT x z :=
  r.lt_of_lt_of_le h (r.le_of_lt k)

theorem pos_iff (x : D) : r.LT (r.emb 0) x ↔ x ≠ r.emb 0 :=
  not_congr (r.le_zero_iff x)

theorem one_pos : r.LT (r.emb 0) (r.emb 1) := fun h => by
  have := (r.le 1 0).mp h
  omega

theorem add_lt (x y z : D) :
    r.LT (r.addFn x z) (r.addFn y z) ↔ r.LT x y :=
  not_congr (r.add_le y x z)

theorem add_lt_left (x y z : D) :
    r.LT (r.addFn z x) (r.addFn z y) ↔ r.LT x y :=
  not_congr (r.add_le_left y x z)

theorem lt_succ (x : D) : r.LT x (r.addFn x (r.emb 1)) := by
  have h := (r.add_lt_left _ _ x).mpr r.one_pos
  rwa [r.add_zero] at h

theorem lt_iff (x y : D) : r.LT x y ↔ M.le (r.addFn x (r.emb 1)) y :=
  ⟨r.discrete, r.lt_of_lt_of_le (r.lt_succ x)⟩

theorem lt_succ_iff (x y : D) : r.LT x (r.addFn y (r.emb 1)) ↔ M.le x y := by
  rw [r.lt_iff, r.add_le]

theorem one_le_iff (x : D) : M.le (r.emb 1) x ↔ x ≠ r.emb 0 := by
  rw [← r.pos_iff, r.lt_iff, r.zero_add]

theorem le_of_not_lt (h : ¬ r.LT x y) : M.le y x := Classical.byContradiction h

/-! ## Multiplication and positive factors -/

theorem mul_le_left (x y z : D) (hz : z ≠ r.emb 0) :
    M.le (r.mulFn z x) (r.mulFn z y) ↔ M.le x y := by
  rw [r.mul_comm z x, r.mul_comm z y, r.mul_le x y z hz]

theorem mul_lt (x y z : D) (hz : z ≠ r.emb 0) :
    r.LT (r.mulFn x z) (r.mulFn y z) ↔ r.LT x y :=
  not_congr (r.mul_le y x z hz)

theorem mul_lt_left (x y z : D) (hz : z ≠ r.emb 0) :
    r.LT (r.mulFn z x) (r.mulFn z y) ↔ r.LT x y :=
  not_congr (r.mul_le_left y x z hz)

theorem mul_cancel (hz : z ≠ r.emb 0) (h : r.mulFn x z = r.mulFn y z) : x = y := by
  apply r.antisymm
  · exact (r.mul_le _ _ z hz).mp (by rw [h]; exact r.refl _)
  · exact (r.mul_le _ _ z hz).mp (by rw [h]; exact r.refl _)

theorem mul_left_cancel (hz : z ≠ r.emb 0) (h : r.mulFn z x = r.mulFn z y) : x = y := by
  rw [r.mul_comm z x, r.mul_comm z y] at h
  exact r.mul_cancel hz h

theorem mul_le_mul_right (z : D) (h : M.le x y) : M.le (r.mulFn x z) (r.mulFn y z) := by
  by_cases he : z = r.emb 0
  · rw [he, r.mul_zero, r.mul_zero]
    exact r.refl _
  · exact (r.mul_le _ _ _ he).mpr h

theorem mul_le_mul_left (z : D) (h : M.le x y) : M.le (r.mulFn z x) (r.mulFn z y) := by
  rw [r.mul_comm z x, r.mul_comm z y]
  exact r.mul_le_mul_right _ h

theorem mul_le_mul (h : M.le x y) (k : M.le z w) :
    M.le (r.mulFn x z) (r.mulFn y w) :=
  r.trans (r.mul_le_mul_right z h) (r.mul_le_mul_left y k)

theorem mul_pos (hx : r.LT (r.emb 0) x) (hy : r.LT (r.emb 0) y) :
    r.LT (r.emb 0) (r.mulFn x y) := by
  have h := (r.mul_lt _ _ y ((r.pos_iff y).mp hy)).mpr hx
  rwa [r.zero_mul] at h

theorem mul_ne_zero (hx : x ≠ r.emb 0) (hy : y ≠ r.emb 0) : r.mulFn x y ≠ r.emb 0 :=
  (r.pos_iff _).mp (r.mul_pos ((r.pos_iff _).mpr hx) ((r.pos_iff _).mpr hy))

theorem mul_eq_zero (x y : D) : r.mulFn x y = r.emb 0 ↔ x = r.emb 0 ∨ y = r.emb 0 := by
  constructor
  · intro h
    by_cases hy : y = r.emb 0
    · exact Or.inr hy
    · exact Or.inl (r.mul_cancel hy (h.trans (r.zero_mul y).symm))
  · rintro (rfl | rfl)
    · exact r.zero_mul _
    · exact r.mul_zero _

theorem le_mul_of_pos_right (x : D) (hy : r.LT (r.emb 0) y) : M.le x (r.mulFn x y) := by
  have h := r.mul_le_mul_left x ((r.one_le_iff y).mpr ((r.pos_iff y).mp hy))
  rwa [r.mul_one] at h

theorem le_mul_of_pos_left (x : D) (hy : r.LT (r.emb 0) y) : M.le x (r.mulFn y x) := by
  rw [r.mul_comm]
  exact r.le_mul_of_pos_right x hy

theorem add_lt_add_of_lt_of_le (h : r.LT x y) (k : M.le z w) :
    r.LT (r.addFn x z) (r.addFn y w) :=
  r.lt_of_lt_of_le ((r.add_lt x y z).mpr h) ((r.add_le_left z w y).mpr k)

theorem add_lt_add_of_le_of_lt (h : M.le x y) (k : r.LT z w) :
    r.LT (r.addFn x z) (r.addFn y w) :=
  r.lt_of_le_of_lt ((r.add_le x y z).mpr h) ((r.add_lt_left z w y).mpr k)

theorem lt_add_of_pos_right (x : D) (hy : r.LT (r.emb 0) y) : r.LT x (r.addFn x y) := by
  have h := (r.add_lt_left _ _ x).mpr hy
  rwa [r.add_zero] at h

theorem lt_add_of_pos_left (x : D) (hy : r.LT (r.emb 0) y) : r.LT x (r.addFn y x) := by
  rw [r.add_comm]
  exact r.lt_add_of_pos_right x hy

theorem add_eq_zero (x y : D) : r.addFn x y = r.emb 0 ↔ x = r.emb 0 ∧ y = r.emb 0 := by
  constructor
  · intro h
    have hx := r.le_add_right x y
    have hy := r.le_add_left y x
    rw [h] at hx hy
    exact ⟨(r.le_zero_iff x).mp hx, (r.le_zero_iff y).mp hy⟩
  · rintro ⟨rfl, rfl⟩
    exact r.add_zero _

theorem lt_emb (n m : Nat) : r.LT (r.emb n) (r.emb m) ↔ n < m :=
  (not_congr (r.le m n)).trans Nat.not_le

theorem lt_iff_exists_add (x y : D) :
    r.LT x y ↔ ∃ z, r.LT (r.emb 0) z ∧ r.addFn x z = y := by
  constructor
  · intro h
    obtain ⟨z, he⟩ := (r.le_iff x y).mp (r.le_of_lt h)
    refine ⟨z, (r.pos_iff _).mpr ?_, he⟩
    intro hz
    rw [hz, r.add_zero] at he
    exact r.ne_of_lt h he
  · rintro ⟨z, hz, rfl⟩
    exact r.lt_add_of_pos_right _ hz

end SIT.Semantics.RingOps
