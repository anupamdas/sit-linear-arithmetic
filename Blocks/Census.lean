import Blocks.Suffix

/-!
# Construction, uniqueness and correctness of the suffix directories

All groups use the same fixed fields. A field can contain zero. In
particular on aligned inputs the only nonzero group fields are the
ones at page starts.
-/
namespace Blocks.Plain
open Blocks.Rank Blocks.Search

def slot (xs : List Digit) (v : Nat → Nat) (i : Nat) : Tape.Cell :=
  ⟨8*i,fwidth xs,v i⟩
def bank (xs : List Digit) (f : Nat → Bool) (v : Nat → Nat) :=
  ((List.range xs.length).filter f).map (slot xs v)
def printed (xs : List Digit) (f : Nat → Bool) (v : Nat → Nat) :=
  Tape.pack (16*xs.length) (bank xs f v)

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

theorem slot_space2 (hi : G xs ∣ i) (hj : G xs ∣ j) (h : i < j) :
    8*i+fwidth xs ≤ 8*j := by
  have hh : G xs ≤ j-i := Nat.le_of_dvd (by omega) (Nat.dvd_sub hj hi)
  have : fwidth xs ≤ G xs := group_ge _
  omega

theorem bank_good (hf : indices xs f) (hv : ∀ i, v i ≤ xs.length) :
    Tape.Good (16*xs.length) (bank xs f v) := by
  constructor
  · intro c hc
    obtain ⟨i,hi,_,rfl⟩ := bank_spec.mp hc
    constructor
    · have := bits_le xs.length
      simp only [slot,fwidth]
      omega
    · have g : v i ≤ 3*xs.length := Nat.le_trans (hv i) (by omega)
      exact Nat.lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (fwidth_bound _ g))
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · intro a ha b hb
    obtain ⟨i,_,h1,rfl⟩ := bank_spec.mp ha
    obtain ⟨j,_,h2,rfl⟩ := bank_spec.mp hb
    rcases Nat.lt_trichotomy i j with he|rfl|he
    · exact .inr (.inl (slot_space2 (hf i h1) (hf j h2) he))
    · exact .inl rfl
    · exact .inr (.inr (slot_space2 (hf j h2) (hf i h1) he))

theorem bank_values (hf : indices xs f) (hv : ∀ i, v i ≤ xs.length) :
    record xs f v (printed xs f v) := by
  intro i hi he
  exact Tape.read_pack (bank_good hf hv) (bank_spec.mpr ⟨i,hi,he,rfl⟩)

theorem bank_unique (ha : located xs f a) (h : record xs f v a)
    (hf : indices xs f) (hv : ∀ i, v i ≤ xs.length) :
    a = printed xs f v := by
  apply Nat.eq_of_testBit_eq
  intro i
  let covered := ∃ b < xs.length, f b = true ∧ 8*b ≤ i ∧ i < 8*b+fwidth xs
  by_cases hc : covered
  · obtain ⟨b,hb,g,hlo,hhi⟩ := hc
    have rwbit (x : Nat) (hx : record xs f v x) :
        x.testBit i = (v b).testBit (i-8*b) := by
      rw [← hx b hb g,rawCount,Tape.bit_read _ _ (by omega),Nat.add_sub_of_le hlo]
    rw [rwbit _ h,rwbit _ (bank_values hf hv)]
  · have no (x : Nat) (hx : located xs f x) : x.testBit i = false := by
      cases he : x.testBit i
      · rfl
      · exact False.elim (hc (hx.2 i he))
    rw [no _ ha,no _ (bank_located ..)]


theorem group_indices (xs : List Digit) : indices xs (groups xs) :=
  fun _ h => begins_iff.mp h

variable (c : Channel) {u : Tables}

theorem amount_le (xs : List Digit) (i : Nat) : amount c xs i ≤ xs.length :=
  Nat.le_trans (Nat.sub_le ..) (back_le ..)

def tables (xs : List Digit) : Tables :=
  ⟨dictionary c xs,printed xs (groups xs) (amount c xs),printed xs (pages xs) (back c xs)⟩

structure Test (c : Channel) (xs : List Digit) (u : Tables) : Prop where
  dict : valid c xs u.d
  inG : located xs (groups xs) u.g
  near : gtest c xs u.d u.g
  inP : located xs (pages xs) u.p
  far : ptest xs u.g u.p

theorem make (xs : List Digit) : Test c xs (tables c xs) := by
  have h := exists_valid c xs
  have g := bank_values (group_indices xs) (amount_le c xs)
  exact ⟨h,bank_located ..,(gtest_iff c h).mpr g,bank_located ..,
    (ptest_iff c g).mpr (bank_values (page_indices _) (back_le c xs))⟩

variable {c}

theorem Test.memG (h : Test c xs u) : record xs (groups xs) (amount c xs) u.g :=
  (gtest_iff c h.dict).mp h.near

theorem Test.memP (h : Test c xs u) : record xs (pages xs) (back c xs) u.p :=
  (ptest_iff c h.memG).mp h.far

theorem Test.unique (h : Test c xs u) : u = tables c xs := by
  have ed := Plain.unique c h.dict
  have eg := bank_unique h.inG h.memG (group_indices _) (amount_le c _)
  have ep := bank_unique h.inP h.memP (page_indices _) (back_le c _)
  cases u
  simp_all only [tables,Tables.mk.injEq,true_and]

theorem Test.suffix (h : Test c xs u) (i : Nat) :
    Plain.suffix c xs u.d u.g u.p i = back c xs i :=
  suffix_eq c h.dict h.memG h.memP _

def lookup (c : Channel) (xs : List Digit) (u : Tables) (i j : Nat) :=
  suffix c xs u.d u.g u.p i - suffix c xs u.d u.g u.p (i+j)

theorem Test.lookup (h : Test c xs u) (i j : Nat) :
    Plain.lookup c xs u i j = freq c ((xs.drop i).take j) := by
  rw [Plain.lookup,h.suffix,h.suffix,range c xs i j,Nat.add_sub_cancel]
  rfl

theorem Test.bounds (h : Test c xs u) :
    u.d < 2^xs.length ∧ u.g < 2^(16*xs.length) ∧ u.p < 2^(16*xs.length) := by
  refine ⟨?_,h.inG.1,h.inP.1⟩
  have hd := h.dict
  unfold valid at hd
  split at hd
  · exact hd.1
  · rw [hd]
    exact Nat.two_pow_pos _

theorem Test.page_changed (h : Test c xs u) (hi : i < xs.length)
    (hd : R xs ∣ i) (hp : 0 < back c xs i) :
    ∃ j < bits xs.length+2, Tape.flip u.p (8*i+j) := by
  have e := h.memP i hi (begins_iff.mpr hd)
  have hb := back_le c xs i
  exact Tape.visible e hp
    (Nat.lt_trans (Nat.lt_succ_self _) (fwidth_bound xs.length (by omega)))

theorem Test.group_set (h : Test c xs u) (hi : u.g.testBit i = true) :
    ∃ j < xs.length, G xs ∣ j ∧ 8*j ≤ i ∧ i < 8*j+fwidth xs ∧ 0 < amount c xs j := by
  obtain ⟨b,hb,hg,lo,up⟩ := h.inG.2 _ hi
  refine ⟨b,hb,begins_iff.mp hg,lo,up,?_⟩
  have eq := congrArg (fun x : Nat => x.testBit (i-8*b)) (h.memG b hb hg)
  simp only [rawCount,Tape.bit_read _ _ (by omega : i-8*b < fwidth xs),Nat.add_sub_of_le lo,hi] at eq
  apply Nat.pos_of_ne_zero
  intro e
  rw [e,Tape.bit_zero] at eq
  contradiction

theorem Test.page_set (h : Test c xs u) (hi : u.p.testBit i = true) :
    ∃ j < xs.length, R xs ∣ j ∧ 8*j ≤ i ∧ i < 8*j+fwidth xs := by
  obtain ⟨b,hb,hg,lo,up⟩ := h.inP.2 _ hi
  exact ⟨b,hb,begins_iff.mp hg,lo,up⟩

end Blocks.Plain

