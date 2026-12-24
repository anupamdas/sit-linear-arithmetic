import Blocks.LocalRanks

/-!
# A regular two-level rank directory

Each page start stores the count from that position to the end of
the text. Every group start stores the count through the end of the
page. The local equations determine both sets of fields.
-/
namespace Blocks.Plain
open Blocks.Rank Blocks.Search

variable {xs : List Digit} {j b k m i t g p : Nat} (c : Channel)

def stop (xs : List Digit) (i : Nat) := pageAt xs i + R xs
def groups (xs : List Digit) := begins (G xs)
def amount (xs : List Digit) (i : Nat) :=
  back c xs i - back c xs (stop xs i)
def gtotal (xs : List Digit) (t i : Nat) :=
  small c xs t i (min (G xs) (xs.length-i))
def gnext (xs : List Digit) (g i : Nat) :=
  if i+G xs < min (stop xs i) xs.length then rawCount xs g (i+G xs) else 0
def after (xs : List Digit) (p i : Nat) :=
  if i < xs.length then rawCount xs p i else 0
def record (xs : List Digit) (f : Nat → Bool) (v : Nat → Nat) (a : Nat) :=
  ∀ i < xs.length, f i = true → rawCount xs a i = v i
def gtest (xs : List Digit) (t g : Nat) :=
  record xs (groups xs) (fun i => gtotal c xs t i + gnext xs g i) g
def ptest (xs : List Digit) (g p : Nat) :=
  record xs (pages xs) (fun i => rawCount xs g i + after xs p (i+R xs)) p
def suffix (xs : List Digit) (t g p i : Nat) :=
  if i < xs.length then
    let b := aligned (G xs) i
    rawCount xs g b + after xs p (stop xs b) - small c xs t b (i-b)
  else 0

theorem stop_more (xs : List Digit) (i : Nat) : i < stop xs i := (page_loc xs i).2.2

theorem stop_dvd (xs : List Digit) (i : Nat) : R xs ∣ stop xs i :=
  Nat.dvd_add (page_loc xs i).1 (Nat.dvd_refl _)

theorem next_le (hd : G xs ∣ i) : i + G xs ≤ stop xs i := by
  have := stop_more xs i
  have hh : G xs ≤ stop xs i - i :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt (stop_more xs i))
      (Nat.dvd_sub (Nat.dvd_trans (page_G xs) (stop_dvd ..)) hd)
  omega

theorem same_stop (lo : i ≤ j) (hi : j < stop xs i) : stop xs j = stop xs i := by
  rw [stop,stop,same_page (page_loc xs i).1
    (Nat.le_trans (page_loc xs i).2.1 lo) hi]

theorem gsum (h : valid c xs t) (hi : i < xs.length) (hd : G xs ∣ i) :
    back c xs i = gtotal c xs t i + back c xs (i+G xs) := by
  have hh := small_back c (b := i) (m := min (G xs) (xs.length-i)) h
    (Nat.dvd_trans (piece_G _) hd) (by omega)
  unfold gtotal
  rw [hh]
  by_cases e : i+G xs ≤ xs.length
  · rw [Nat.min_eq_left (by omega)]
  · rw [back_last c (by omega : xs.length ≤ i+G xs),
      back_last c (by omega : xs.length ≤ i + min (G xs) (xs.length-i))]

theorem gstep (h : valid c xs t) (hi : i < xs.length) (hd : G xs ∣ i)
    (prev : ∀ j, i < j → j < xs.length → G xs ∣ j →
       rawCount xs g j = amount c xs j) :
    amount c xs i = gtotal c xs t i + gnext xs g i := by
  have hi' := gsum c h hi hd
  have lo := next_le hd
  have le := back_mono c xs lo
  rw [amount,gnext]
  split
  · rename_i e
    rw [prev _ (by have := G_pos xs; omega) (by omega) (Nat.dvd_add hd (Nat.dvd_refl _)),
      amount,same_stop (by omega : i ≤ i + G xs) (by omega)]
    omega
  · rename_i e
    have u : back c xs (i + G xs) = back c xs (stop xs i) := by
      by_cases g : i+G xs = stop xs i
      · rw [g]
      rw [back_last c (by omega : xs.length ≤ i+G xs),back_last c (by omega : xs.length ≤ stop xs i)]
    omega

theorem backwards {P : Nat → Prop} (n : Nat)
    (step : ∀ i, i < n → (∀ j, i < j → j < n → P j) → P i) : ∀ i, i < n → P i := by
  suffices ∀ d i, n-i = d → i < n → P i from fun i hi => this _ i rfl hi
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro i he hi
    exact step i hi (fun j hj hn => ih (n-j) (by omega) j rfl hn)

theorem gtest_iff (h : valid c xs t) : gtest c xs t g ↔ record xs (groups xs) (amount c xs) g := by
  constructor
  · intro law
    apply backwards
    intro i hi ih hd
    rw [law i hi hd,gstep c (g := g) h hi (begins_iff.mp hd)
      (fun _ a b d => ih _ a b (begins_iff.mpr d))]
  · intro matchG i hi hd
    rw [matchG i hi hd,gstep c (g := g) h hi (begins_iff.mp hd)
      (fun _ _ e d => matchG _ e (begins_iff.mpr d))]

theorem after_eq (i : Nat) (read : i < xs.length → rawCount xs p i = back c xs i) :
    after xs p i = back c xs i := by
  rw [after]
  split
  · exact read (by assumption)
  · exact (back_last c (by omega)).symm

theorem pstep (a : record xs (groups xs) (amount c xs) g)
    (hi : i < xs.length) (hd : R xs ∣ i)
    (prev : ∀ j, i < j → j < xs.length → R xs ∣ j → rawCount xs p j = back c xs j) :
    back c xs i = rawCount xs g i + after xs p (i+R xs) := by
  have eq : pageAt xs i = i :=
    aligned_eq (R_pos _) hd (Nat.le_refl _) (by have := R_pos xs; omega)
  rw [a _ hi (begins_iff.mpr (Nat.dvd_trans (page_G xs) hd)),amount,stop,eq,
      after_eq c _ (fun hh => prev _ (by have := R_pos xs; omega)
        hh (Nat.dvd_add hd (Nat.dvd_refl _))),
      Nat.sub_add_cancel (back_mono c _ (Nat.le_add_right ..))]

theorem ptest_iff (a : record xs (groups xs) (amount c xs) g) :
    ptest xs g p ↔ record xs (pages xs) (back c xs) p := by
  constructor
  · intro law
    apply backwards
    intro i hi ih hd
    rw [law i hi hd,pstep c (p := p) a hi (begins_iff.mp hd)
      (fun _ x y d => ih _ x y (begins_iff.mpr d))]
  · intro r i hi hd
    rw [r i hi hd,pstep c (p := p) a hi (begins_iff.mp hd)
      (fun _ _ y d => r _ y (begins_iff.mpr d))]

theorem suffix_eq (h : valid c xs t) (a : record xs (groups xs) (amount c xs) g)
    (z : record xs (pages xs) (back c xs) p) (i : Nat) :
    suffix c xs t g p i = back c xs i := by
  rw [suffix]
  split
  · rename_i hi
    let b := aligned (G xs) i
    have hb : b ≤ i := aligned_le .. 
    have hd : G xs ∣ b := aligned_dvd .. 
    have eq := small_back c (b := b) (m := i-b) h (Nat.dvd_trans (piece_G xs) hd) (by omega)
    rw [Nat.add_sub_of_le hb] at eq
    change rawCount xs g b + after xs p (stop xs b) - small c xs t b (i-b) = _
    rw [a b (by omega) (begins_iff.mpr hd),amount,after_eq c _ (fun e =>
      z _ e (begins_iff.mpr (stop_dvd ..))),
      Nat.sub_add_cancel (back_mono c _ (Nat.le_of_lt (stop_more ..)))]
    omega
  · exact (back_last c (by omega)).symm

end Blocks.Plain

