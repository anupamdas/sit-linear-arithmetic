import SIT.Hilbert

/-!
# Arithmetic in the relational language

The finite base uses graphs for zero, successor, addition, and multiplication.
Each formula is universally closed.  We check its semantics in the standard
natural numbers and separately check the induction scheme, including the
freshness condition on the auxiliary variable.
-/

namespace SIT.Arithmetic

abbrev Val := Nat → Nat

def set (σ : Val) (x n : Nat) : Val := fun i => if i = x then n else σ i

@[simp] theorem set_self (σ : Val) (x n : Nat) : set σ x n x = n := by
  simp [set]

@[simp] theorem set_other {y x : Nat} (h : y ≠ x) (σ : Val) (n : Nat) :
    set σ x n y = σ y := by
  simp [set, h]

def atomSat (σ : Val) : Atom → Prop
  | .eq x y => σ x = σ y
  | .zero x => σ x = 0
  | .succ x y => σ x + 1 = σ y
  | .add x y z => σ x + σ y = σ z
  | .mul x y z => σ x * σ y = σ z
  | .le x y => σ x ≤ σ y

/-- Bounded universal quantification has the semantics of its expansion
`∀x (x ≤ y → A)`, including when the two variable names coincide. -/
def sat (σ : Val) : Fm → Prop
  | .atom a => atomSat σ a
  | .hole i _ => nomatch i
  | .imp a b => sat σ a → sat σ b
  | .neg a => ¬ sat σ a
  | .iff a b => sat σ a ↔ sat σ b
  | .all x a => ∀ n, sat (set σ x n) a
  | .bd x y a => ∀ n, n ≤ set σ x n y → sat (set σ x n) a

def valid (a : Fm) : Prop := ∀ σ, sat σ a

theorem sat_conj (σ : Val) (a b : Fm) :
    sat σ (Form.conj a b) ↔ sat σ a ∧ sat σ b := by
  classical
  simp [Form.conj, sat]

theorem sat_ex (σ : Val) (x : Nat) (a : Fm) :
    sat σ (Form.ex x a) ↔ ∃ n, sat (set σ x n) a := by
  classical
  simp [Form.ex, sat]

theorem atomSat_congr (a : Atom) {σ τ : Val}
    (h : ∀ i ∈ a.vars, σ i = τ i) : atomSat σ a ↔ atomSat τ a := by
  cases a <;> simp [Atom.vars] at h <;> simp [atomSat, h]

theorem sat_congr (a : Fm) {σ τ : Val}
    (h : ∀ i ∈ a.vars, σ i = τ i) : sat σ a ↔ sat τ a := by
  induction a generalizing σ τ with
  | atom a => exact atomSat_congr a h
  | hole i => cases i
  | imp a b iha ihb | iff a b iha ihb =>
    have ha := iha (σ := σ) (τ := τ) (fun i hi => h i (List.mem_append_left _ hi))
    have hb := ihb (σ := σ) (τ := τ) (fun i hi => h i (List.mem_append_right _ hi))
    simp [sat, ha, hb]
  | neg a ih => exact not_congr (ih h)
  | all x a ih =>
    apply forall_congr'
    intro n
    apply ih
    intro i hi
    simp [set, h i (List.mem_cons_of_mem _ hi)]
  | bd x y a ih =>
    apply forall_congr'
    intro n
    have hy : σ y = τ y := h y (by simp [Form.vars])
    have ha : sat (set σ x n) a ↔ sat (set τ x n) a := by
      apply ih
      intro i hi
      simp [set, h i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))]
    rw [ha]
    simp [set, hy]

/-- Variable 0 carries the induction argument. Variable 1 is auxiliary.
The proof works for all formulas meeting the freshness condition, in
particular every allowed bounded instance. -/
theorem induction_valid (b : Fm) (fresh : 1 ∉ b.vars) :
    valid (Form.inductionAx b) := by
  intro σ
  have erase (i j : Nat) :
      sat (set (set σ 1 i) 0 j) b ↔ sat (set σ 0 j) b := by
    apply sat_congr
    intro k hk
    have h : k ≠ 1 := by intro he; subst k; contradiction
    simp [set, h]
  simp only [Form.inductionAx, Form.eq, sat, sat_conj, atomSat, set_self,
    set_other (by decide : 1 ≠ 0), erase]
  rintro ⟨hz, hs⟩ n
  induction n with
  | zero => exact hz 0 rfl
  | succ n ih =>
    apply hs n _ (n + 1) rfl
    intro j hj
    subst j
    exact ih

/-! ## Finite axioms

For readability each item is written with explicit variable numbers. The
common closure below binds the seven variables numbered 0 through 6.
-/

open Form (imp neg iff ex)

private def E (x y : Nat) : Fm := .atom (.eq x y)
private def Z (x : Nat) : Fm := .atom (.zero x)
private def S (x y : Nat) : Fm := .atom (.succ x y)
private def A (x y z : Nat) : Fm := .atom (.add x y z)
private def M (x y z : Nat) : Fm := .atom (.mul x y z)
private def L (x y : Nat) : Fm := .atom (.le x y)

private def graphs : List Fm := [
  ex 0 (Z 0),
  imp (Z 0) (imp (Z 1) (E 0 1)),
  ex 1 (S 0 1),
  imp (S 0 1) (imp (S 0 2) (E 1 2)),
  ex 2 (A 0 1 2),
  imp (A 0 1 2) (imp (A 0 1 3) (E 2 3)),
  ex 2 (M 0 1 2),
  imp (M 0 1 2) (imp (M 0 1 3) (E 2 3))]

private def semiring : List Fm := [
  imp (Z 0) (A 1 0 1),
  imp (Z 0) (M 1 0 0),
  imp (Z 0) (imp (S 0 1) (M 2 1 2)),
  imp (Z 0) (imp (S 0 1) (iff (S 2 3) (A 2 1 3))),
  imp (A 0 1 2) (A 1 0 2),
  imp (M 0 1 2) (M 1 0 2),
  imp (A 0 1 3) (imp (A 3 2 4) (imp (A 1 2 5) (A 0 5 4))),
  imp (M 0 1 3) (imp (M 3 2 4) (imp (M 1 2 5) (M 0 5 4))),
  imp (A 1 2 3) (imp (M 0 1 4) (imp (M 0 2 5)
    (imp (A 4 5 6) (M 0 3 6))))]

private def discrete : List Fm := [
  imp (Z 0) (neg (S 1 0)),
  imp (S 0 2) (imp (S 1 2) (E 0 1)),
  imp (neg (Z 0)) (ex 1 (S 1 0)),
  imp (Z 0) (L 0 1),
  L 0 0,
  imp (L 0 1) (imp (L 1 0) (E 0 1)),
  imp (L 0 1) (imp (L 1 2) (L 0 2)),
  imp (neg (L 0 1)) (L 1 0),
  iff (L 0 1) (ex 2 (A 0 2 1)),
  imp (S 0 1) (neg (L 1 0)),
  imp (S 0 1) (imp (neg (L 2 0)) (L 1 2))]

private def compatible : List Fm := [
  imp (A 0 2 3) (imp (A 1 2 4) (iff (L 0 1) (L 3 4))),
  imp (M 0 2 3) (imp (M 1 2 4) (imp (L 0 1) (L 3 4))),
  imp (neg (Z 2)) (imp (M 0 2 3) (imp (M 1 2 4) (imp (L 3 4) (L 0 1))))]

def close (a : Fm) : Fm := (List.range 7).foldr Form.all a

/-- A finite relational presentation of nonnegative discretely ordered
commutative semirings with total, single-valued arithmetic operations. -/
def base : List Fm :=
  (graphs ++ semiring ++ discrete ++ compatible).map close

private theorem graphs_valid {a : Fm} (h : a ∈ graphs) : valid a := by
  simp only [graphs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ
    simp [E, Z, S, A, M, sat_ex, sat, atomSat, set]
  all_goals omega

private theorem semiring_valid {a : Fm} (h : a ∈ semiring) : valid a := by
  simp only [semiring, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ
    simp only [Z, S, A, M, sat, atomSat]
  · intro hz
    rw [hz, Nat.add_zero]
  · intro hz
    rw [hz, Nat.mul_zero]
  · intro hz hs
    rw [← hs, hz, Nat.zero_add, Nat.mul_one]
  · intro hz hs
    rw [← hs, hz, Nat.zero_add]
  · intro ha
    rw [Nat.add_comm, ha]
  · intro hm
    rw [Nat.mul_comm, hm]
  · intro ha hb hc
    rw [← hc, ← hb, ← ha, Nat.add_assoc]
  · intro ha hb hc
    rw [← hc, ← hb, ← ha, Nat.mul_assoc]
  · intro ha hb hc hd
    rw [← ha, ← hd, ← hb, ← hc, Nat.mul_add]

private theorem discrete_valid {a : Fm} (h : a ∈ discrete) : valid a := by
  simp only [discrete, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro σ
    simp [E, Z, S, A, L, sat_ex, sat, atomSat, set]
  all_goals try omega
  · exact ⟨Nat.le.dest, fun ⟨_, e⟩ => Nat.le.intro e⟩

private theorem compatible_valid {a : Fm} (h : a ∈ compatible) : valid a := by
  simp only [compatible, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  all_goals
    intro σ
    simp only [Z, A, M, L, sat, atomSat]
  · omega
  · intro ha hb hlo
    rw [← ha, ← hb]
    exact Nat.mul_le_mul_right _ hlo
  · intro hn ha hb hlo
    rw [← ha, ← hb] at hlo
    exact Nat.le_of_mul_le_mul_right hlo (Nat.pos_of_ne_zero hn)

theorem close_valid {a : Fm} (h : valid a) : valid (close a) := by
  have aux (xs : List Nat) : valid (xs.foldr Form.all a) := by
    induction xs with
    | nil => exact h
    | cons x xs ih => exact fun σ n => ih (set σ x n)
  exact aux _

theorem base_valid {a : Fm} (h : a ∈ base) : valid a := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  apply close_valid
  simp only [List.mem_append] at hb
  rcases hb with ((hg | hs) | hd) | hc
  · exact graphs_valid hg
  · exact semiring_valid hs
  · exact discrete_valid hd
  · exact compatible_valid hc

/-! ## Soundness of the Hilbert calculus over the finite base -/

@[simp] theorem set_current (σ : Val) (x : Nat) : set σ x (σ x) = σ := by
  funext k
  by_cases h : k = x
  · subst k; simp
  · simp [h]

@[simp] theorem set_twice (σ : Val) (x n m : Nat) :
    set (set σ x n) x m = set σ x m := by
  funext k
  by_cases h : k = x <;> simp [set, h]

theorem set_swap (σ : Val) {x y : Nat} (hne : x ≠ y) (n m : Nat) :
    set (set σ x n) y m = set (set σ y m) x n := by
  funext k
  by_cases hk : k = x
  · subst k; simp [hne]
  · simp [set, hk]

theorem coord_congr (c : Coord) (σ : Val) {x y : Nat} (e : σ x = σ y) :
    atomSat σ (c.fill x) ↔ atomSat σ (c.fill y) := by
  cases c <;> simp [Coord.fill, atomSat, e]

theorem ax_valid {a : Fm} (h : Ax base Empty a) : valid a := by
  classical
  intro σ
  cases h with
  | k A B => exact fun ha _ => ha
  | s A B C => exact fun habc hab ha => habc ha (hab ha)
  | cl A B => exact fun h hb => Classical.byContradiction fun na => h na hb
  | iL A B => exact fun h => h.mp
  | iR A B => exact fun h => h.mpr
  | iI A B => exact fun f g => ⟨f, g⟩
  | dist x A B => exact fun h ha n => h n (ha n)
  | t x A =>
    intro h
    simpa using h (σ x)
  | four x A =>
    intro h n m
    rw [set_twice]
    exact h m
  | comm x y A =>
    intro h m n
    by_cases he : x = y
    · subst y; exact h m n
    · rw [← set_swap σ he n m]
      exact h n m
  | five x A =>
    intro h n h'
    apply h
    intro m
    simpa using h' m
  | eqRefl x => exact rfl
  | eqSymm x y => exact fun h => Eq.symm h
  | eqTrans x y z => exact fun h g => Eq.trans h g
  | den x y h =>
    apply (sat_ex _ _ _).mpr
    exact ⟨σ y, by simp [Form.eq, sat, atomSat, Ne.symm h]⟩
  | ax12 x y A =>
    intro hxy hy n hn
    by_cases he : x = y
    · subst y; exact hy n
    · change σ x = σ y at hxy
      change set σ x n x = set σ x n y at hn
      have hn' : n = σ x := by simpa [Ne.symm he, hxy] using hn
      subst n
      simpa using hy (σ y)
  | congr c x y => exact fun he => (coord_congr c σ he).mp
  | holeCong i => cases i
  | atomVac a x h =>
    intro ha n
    apply (atomSat_congr a (σ := σ) (τ := set σ x n) ?_).mp ha
    intro k hk
    have he : k ≠ x := by intro he; subst k; contradiction
    simp [he]
  | holeVac i => cases i
  | bd x y A _ => simp [sat, atomSat]
  | basic a ha => simpa using base_valid ha σ
  | ind b _ hf => simpa using induction_valid b hf σ

theorem step_valid {Γ : List Fm} {a : Fm}
    (h : Replay.Step (H base Empty) Γ a) (hΓ : ∀ b ∈ Γ, valid b) : valid a := by
  cases h with
  | ax ha => exact ax_valid ha
  | mp ha hab => exact fun σ => hΓ _ hab σ (hΓ _ ha σ)
  | gen x ha => exact fun σ n => hΓ _ ha (set σ x n)

theorem derivation_valid {p : List Fm} (d : Replay.Derivation (H base Empty) [] p) :
    ∀ a ∈ p, valid a := by
  induction d with
  | nil => simp
  | @snoc q b _ s ih =>
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact ih a h
    · have e : a = b := by simpa using h
      subst a
      exact step_valid s (by simpa using ih)

theorem provable_valid {a : Fm} (h : Provable base a) : valid a := by
  obtain ⟨_, d⟩ := h
  exact derivation_valid d _ (by simp)

/-- Consistency in the metatheory, witnessed by the standard model. -/
theorem consistent : ¬ Provable base (Form.bot : Fm) := by
  intro h
  have h' := provable_valid h (fun _ => 0)
  exact h' (fun _ => rfl)

end SIT.Arithmetic
