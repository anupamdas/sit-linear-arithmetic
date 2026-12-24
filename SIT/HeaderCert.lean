import SIT.Header

/-!
# Bounded verification of a diagonal computation

A computation uses three tables a, b, c. Their digits at a marked place
are the time index i and the two register values u, v. The certificate
only demands the initial row and closure of each observed row under a
single transition. This makes soundness independent of the shape of
a proposed table, including for a noncanonical choice of radix.
-/

namespace SIT.Header

def Row (h a b c p i u v : Nat) : Prop :=
  Slot h a p i ∧ Slot h b p u ∧ Slot h c p v

def Next (n z h e a b c p i u v : Nat) : Prop :=
  (i = n → z = F n u v) ∧
  (i < n → ∃ q ≤ e, q = h * p ∧ Mark h e q ∧ Row h a b c q (i + 1) (R u v) (T v))

def Cert (n z w : Nat) : Prop :=
  ∃ h ≤ w, ∃ e ≤ w, ∃ a ≤ w, ∃ b ≤ w, ∃ c ≤ w,
    1 < h ∧ 0 < e ∧ Row h a b c 1 0 r0 t0 ∧
    ∀ p ≤ e, ∀ i ≤ h, ∀ u ≤ h, ∀ v ≤ h,
      Mark h e p → Row h a b c p i u v → Next n z h e a b c p i u v

/-- Read only the rows forced by time indices 0 through n. -/
theorem cert_sound {n z w : Nat} (h : Cert n z w) : z = F n (r n) (t n) := by
  obtain ⟨h, _, e, _, a, _, b, _, c, _, _, he, init, step⟩ := h
  have useStep {p i u v : Nat} (hp : p ≤ e) (hm : Mark h e p)
      (hr : Row h a b c p i u v) : Next n z h e a b c p i u v :=
    step p hp i (Nat.le_of_lt hr.1.1) u (Nat.le_of_lt hr.2.1.1) v
      (Nat.le_of_lt hr.2.2.1) hm hr
  have run (i : Nat) (hi : i ≤ n) :
      ∃ p ≤ e, Mark h e p ∧ Row h a b c p i (r i) (t i) := by
    induction i with
    | zero =>
      rw [r_zero, t_zero]
      exact ⟨1, he, ⟨Nat.one_dvd _, 0, by simp⟩, init⟩
    | succ i ih =>
      obtain ⟨p, hp, hm, hr⟩ := ih (Nat.le_of_lt hi)
      obtain ⟨q, hq, _, hm', hr'⟩ := (useStep hp hm hr).2 hi
      rw [r_succ, t_succ]
      exact ⟨q, hq, hm', hr'⟩
  obtain ⟨p, hp, hm, hr⟩ := run n (Nat.le_refl _)
  exact (useStep hp hm hr).1 rfl

/-- The width is an external witness for each finite computation. -/
private theorem width (n : Nat) :
    ∃ k > 0, ∀ i ≤ n, i < 2 ^ k ∧ r i < 2 ^ k ∧ t i < 2 ^ k := by
  have bound (j : Nat) : ∃ m, ∀ i ≤ j, i ≤ m ∧ r i ≤ m ∧ t i ≤ m := by
    induction j with
    | zero =>
      refine ⟨r 0 + t 0, ?_⟩
      intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      omega
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + (j + 1) + r (j + 1) + t (j + 1), ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · rw [he]
        omega
      · have := hm i (Nat.le_of_lt_succ hl)
        omega
  obtain ⟨m, hm⟩ := bound n
  refine ⟨m + 1, Nat.succ_pos _, ?_⟩
  intro i hi
  have h := hm i hi
  have hpow : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
  omega

theorem cert_exists (n : Nat) : ∃ w, Cert n (F n (r n) (t n)) w := by
  obtain ⟨k, hk, hw⟩ := width n
  let h := 2 ^ k
  let e := h ^ n
  let a := Coding.pack k (n + 1) id
  let b := Coding.pack k (n + 1) r
  let c := Coding.pack k (n + 1) t
  have hh : 1 < h := Nat.lt_of_le_of_lt hk Nat.lt_two_pow_self
  have h0 : 0 < h := Nat.lt_trans (by decide) hh
  have he : 0 < e := Nat.pow_pos h0
  have ha : ∀ j < n + 1, id j < 2 ^ k := fun j hj => (hw j (Nat.le_of_lt_succ hj)).1
  have hb : ∀ j < n + 1, r j < 2 ^ k := fun j hj => (hw j (Nat.le_of_lt_succ hj)).2.1
  have hc : ∀ j < n + 1, t j < 2 ^ k := fun j hj => (hw j (Nat.le_of_lt_succ hj)).2.2
  have row (j : Nat) (hj : j ≤ n) {i u v : Nat} :
      Row h a b c (h ^ j) i u v ↔ i = j ∧ u = r j ∧ v = t j := by
    have hj' := Nat.lt_succ_of_le hj
    unfold Row h a b c
    rw [slot_iff ha hj', slot_iff hb hj', slot_iff hc hj']
    rfl
  refine ⟨h + e + a + b + c, h, by omega, e, by omega, a, by omega,
    b, by omega, c, by omega, hh, he, ?_, ?_⟩
  · exact (row 0 (Nat.zero_le _)).mpr ⟨rfl, r_zero.symm, t_zero.symm⟩
  · intro p _ i _ u _ v _ hm hr
    obtain ⟨j, hj, rfl⟩ := (mark_iff hk).mp hm
    obtain ⟨ei, eu, ev⟩ := (row j hj).mp hr
    subst i u v
    constructor
    · intro eq
      rw [eq]
    · intro hlt
      have hm' : Mark h e (h ^ (j + 1)) := mark_pow h0 hlt
      exact ⟨_, Nat.le_of_dvd he hm'.1, Nat.pow_succ', hm',
        (row (j + 1) hlt).mpr ⟨rfl, (r_succ j).symm, (t_succ j).symm⟩⟩

/-- Existential projection forgets the witness and gives the intended graph. -/
theorem cert_iff {n z : Nat} : (∃ w, Cert n z w) ↔ z = F n (r n) (t n) := by
  constructor
  · rintro ⟨_, h⟩
    exact cert_sound h
  · rintro rfl
    exact cert_exists n

end SIT.Header
