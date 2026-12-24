import Blocks.Checkpoint

/-!
# Building both checkpoint tapes

The group fields occur only near non-ticks. The page fields occur on
a regular grid. Both have space beyond the final printed position.
-/

namespace Blocks.Rank
open Blocks.Search

def slot (xs : List Digit) (v : Nat → Nat) (i : Nat) : Tape.Cell :=
  ⟨8*i,fwidth xs,v i + 1⟩
def bank (xs : List Digit) (f : Nat → Bool) (v : Nat → Nat) :=
  ((List.range xs.length).filter f).map (slot xs v)
def printed (xs : List Digit) (f : Nat → Bool) (v : Nat → Nat) :=
  Tape.pack (16*xs.length) (bank xs f v)

def located (xs : List Digit) (f : Nat → Bool) (a : Nat) :=
  a < 2^(16*xs.length) ∧
  ∀ i, a.testBit i = true → ∃ b < xs.length, f b = true ∧ 8*b ≤ i ∧ i < 8*b+fwidth xs

def indices (xs : List Digit) (f : Nat → Bool) :=
  ∀ i, f i = true → G xs ∣ i

variable {xs : List Digit} {f : Nat → Bool} {v : Nat → Nat} {a i j : Nat}

theorem bank_spec {c : Tape.Cell} :
    c ∈ bank xs f v ↔ ∃ i < xs.length, f i = true ∧ slot xs v i = c := by
  simp [bank,and_assoc]

theorem bank_located (xs : List Digit) (f : Nat → Bool) (v : Nat → Nat) :
    located xs f (printed xs f v) := by
  refine ⟨Tape.pack_lt ..,?_⟩
  intro i hi
  obtain ⟨c,hc,h⟩ := Tape.source hi
  obtain ⟨b,hb,hf,rfl⟩ := bank_spec.mp hc
  exact ⟨_,hb,hf,h⟩

theorem slot_space (hi : G xs ∣ i) (hj : G xs ∣ j) (h : i < j) :
    8*i+fwidth xs ≤ 8*j := by
  have hh : G xs ≤ j-i := Nat.le_of_dvd (by omega) (Nat.dvd_sub hj hi)
  have : fwidth xs ≤ G xs := group_ge _
  omega

theorem bank_good (hf : indices xs f) (hv : ∀ i, v i ≤ 3*i) :
    Tape.Good (16*xs.length) (bank xs f v) := by
  constructor
  · intro c hc
    obtain ⟨i,hi,_,rfl⟩ := bank_spec.mp hc
    constructor
    · have := bits_le xs.length
      simp only [slot,fwidth]
      omega
    · have g := Nat.le_trans (hv i) (Nat.mul_le_mul_left 3 (Nat.le_of_lt hi))
      exact Nat.lt_of_lt_of_le (fwidth_bound _ g)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · intro a ha b hb
    obtain ⟨i,_,h1,rfl⟩ := bank_spec.mp ha
    obtain ⟨j,_,h2,rfl⟩ := bank_spec.mp hb
    rcases Nat.lt_trichotomy i j with he|rfl|he
    · exact .inr (.inl (slot_space (hf i h1) (hf j h2) he))
    · exact .inl rfl
    · exact .inr (.inr (slot_space (hf j h2) (hf i h1) he))

theorem bank_values (hf : indices xs f) (hv : ∀ i, v i ≤ 3*i) :
    stores xs f v (printed xs f v) := by
  intro i hi he
  exact Tape.read_pack (bank_good hf hv) (bank_spec.mpr ⟨i,hi,he,rfl⟩)

theorem bank_unique (ha : located xs f a) (h : stores xs f v a)
    (hf : indices xs f) (hv : ∀ i, v i ≤ 3*i) :
    a = printed xs f v := by
  apply Nat.eq_of_testBit_eq
  intro i
  let covered := ∃ b < xs.length, f b = true ∧ 8*b ≤ i ∧ i < 8*b+fwidth xs
  by_cases hc : covered
  · obtain ⟨b,hb,g,hlo,hhi⟩ := hc
    have rwbit (x : Nat) (hx : stores xs f v x) :
        x.testBit i = (v b + 1).testBit (i-8*b) := by
      rw [← hx b hb g,rawCount,Tape.bit_read _ _ (by omega),Nat.add_sub_of_le hlo]
    rw [rwbit _ h,rwbit _ (bank_values hf hv)]
  · have no (x : Nat) (hx : located xs f x) : x.testBit i = false := by
      cases he : x.testBit i
      · rfl
      · exact False.elim (hc (hx.2 i he))
    rw [no _ ha,no _ (bank_located ..)]

theorem act_indices (xs : List Digit) : indices xs (active xs) :=
  fun _ h => (active_iff.mp h).1

theorem page_indices (xs : List Digit) : indices xs (pages xs) :=
  fun _ h => Nat.dvd_trans (page_G xs) (begins_iff.mp h)

theorem groupVal_bound (xs : List Digit) (i : Nat) : groupVal xs i ≤ 3*i :=
  Nat.le_trans (Nat.sub_le ..) (sumTo_le ..)

structure Tables where
  d : Nat
  g : Nat
  p : Nat
  deriving DecidableEq

structure Correct (xs : List Digit) (u : Tables) : Prop where
  dict : valid xs u.d
  groups : located xs (active xs) u.g
  glaw : groupCheck xs u.d u.g
  pages : located xs (pages xs) u.p
  plaw : pageCheck xs u.d u.g u.p

def tables (xs : List Digit) : Tables :=
  ⟨dictionary xs, printed xs (active xs) (groupVal xs), printed xs (pages xs) (sumTo xs)⟩

theorem make (xs : List Digit) : Correct xs (tables xs) := by
  have h := exists_valid xs
  have g := group_complete h (bank_values (act_indices _) (groupVal_bound _))
  exact ⟨h,bank_located ..,g,bank_located ..,page_complete h g
    (bank_values (page_indices _) (sumTo_le _))⟩

variable {u : Tables}

theorem Correct.unique (h : Correct xs u) : u = tables xs := by
  have ed := Rank.unique h.dict
  have eg := bank_unique h.groups (group_exact h.dict h.glaw)
    (act_indices _) (groupVal_bound _)
  have ep := bank_unique h.pages (page_exact h.dict h.glaw h.plaw)
    (page_indices _) (sumTo_le _)
  cases u
  simp_all only [tables,Tables.mk.injEq,true_and]

def Tables.query (u : Tables) (xs : List Digit) (i : Nat) := count xs u.d u.g u.p i

theorem Correct.lookup (h : Correct xs u) (hi : i ≤ xs.length) :
    u.query xs i = sumTo xs i :=
  count_ok h.dict h.glaw h.plaw hi

theorem Correct.bounds (h : Correct xs u) :
    u.d < 2^xs.length ∧ u.g < 2^(16*xs.length) ∧ u.p < 2^(16*xs.length) := by
  refine ⟨?_,h.groups.1,h.pages.1⟩
  have d := h.dict
  unfold valid at d
  split at d
  · exact d.1
  · rw [d]
    exact Nat.two_pow_pos _

theorem Correct.group_source (h : Correct xs u) (hi : u.g.testBit i = true) :
    ∃ j < xs.length, xs[j]? ≠ some tick ∧ i ≤ 8*j+fwidth xs ∧ 8*j ≤ i+8*G xs := by
  obtain ⟨b,_,hb,_,_⟩ := h.groups.2 _ hi
  obtain ⟨_,j,hj,_,_,he⟩ := active_iff.mp hb
  exact ⟨j,hj,he,by omega,by omega⟩

theorem Correct.page_source (h : Correct xs u) (hi : u.p.testBit i = true) :
    ∃ b < xs.length, R xs ∣ b ∧ 8*b ≤ i ∧ i < 8*b+fwidth xs := by
  obtain ⟨b,hb,hp,lo,up⟩ := h.pages.2 _ hi
  exact ⟨_,hb,begins_iff.mp hp,lo,up⟩

end Blocks.Rank

