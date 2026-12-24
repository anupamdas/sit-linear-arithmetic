import Blocks.Anchors

/-!
# Checkpoint equations

The group and page tests inspect only earlier checkpoints. The equations
below are sufficient to force all values. In particular they force the
prefix count on every cut, regardless of the shape of the word.
-/

namespace Blocks.Rank
open Blocks.Search

def pageAt (xs : List Digit) (i : Nat) := aligned (R xs) i
def pages (xs : List Digit) (i : Nat) := begins (R xs) i

def groupVal (xs : List Digit) (i : Nat) := sumTo xs i - sumTo xs (pageAt xs i)

def count (xs : List Digit) (t g p i : Nat) :=
  if i = 0 then 0 else
    let r := pageAt xs (i-1)
    rawCount xs p r - 1 + relative xs t g r i

def stores (xs : List Digit) (f : Nat → Bool) (v : Nat → Nat) (a : Nat) :=
  ∀ i < xs.length, f i = true → rawCount xs a i = v i + 1

def groupCheck (xs : List Digit) (t g : Nat) :=
  stores xs (active xs) (fun i => relative xs t g (pageAt xs i) i) g

def pageCheck (xs : List Digit) (t g p : Nat) :=
  stores xs (pages xs) (count xs t g p) p

variable {xs : List Digit} {i j r g p t : Nat}

theorem page_loc (xs : List Digit) (i : Nat) :
    R xs ∣ pageAt xs i ∧ pageAt xs i ≤ i ∧ i < pageAt xs i + R xs :=
  ⟨aligned_dvd ..,aligned_le ..,aligned_lt (R_pos _) i⟩

theorem same_page (hr : R xs ∣ r) (hl : r ≤ j) (hi : j < r+R xs) :
    pageAt xs j = r :=
  aligned_eq (R_pos _) hr hl hi

theorem group_exact (h : valid xs t) (q : groupCheck xs t g) :
    stores xs (active xs) (groupVal xs) g := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi act
    obtain ⟨hd,hlo,hup⟩ := page_loc xs i
    rw [q i hi act,groupVal]
    apply congrArg (· + 1)
    apply relative_eq h hd hlo (Nat.le_of_lt hi)
    intro b hb hb' ht
    rw [ih b hb' (by omega) ht,groupVal,same_page hd hb (by omega)]

theorem relative_correct (h : valid xs t)
    (gval : stores xs (active xs) (groupVal xs) g)
    (hr : R xs ∣ r) (hl : r ≤ i) (hu : i ≤ r+R xs) (hi : i ≤ xs.length) :
    relative xs t g r i = sumTo xs i - sumTo xs r := by
  apply relative_eq h hr hl hi
  intro b hb hb' act
  rw [gval b (by omega) act,groupVal,same_page hr hb (by omega)]

theorem group_complete (h : valid xs t)
    (gval : stores xs (active xs) (groupVal xs) g) : groupCheck xs t g := by
  intro i hi act
  obtain ⟨hd,hlo,hup⟩ := page_loc xs i
  change _ = relative xs t g (pageAt xs i) i + 1
  rw [gval i hi act,groupVal,relative_correct h gval hd hlo
    (Nat.le_of_lt hup) (Nat.le_of_lt hi)]

theorem count_from (h : valid xs t)
    (gval : stores xs (active xs) (groupVal xs) g) (hi : i ≤ xs.length)
    (pval : ∀ j < i, pages xs j = true → rawCount xs p j = sumTo xs j + 1) :
    count xs t g p i = sumTo xs i := by
  by_cases e : i = 0
  · subst i; rfl
  obtain ⟨hd,hlo,hup⟩ := page_loc xs (i-1)
  have hle : pageAt xs (i-1) ≤ i := by omega
  have he := relative_correct h gval hd hle (by omega) hi
  simp only [count,if_neg e,he,pval _ (by omega : pageAt xs (i-1) < i)
    (begins_iff.mpr hd),Nat.add_sub_cancel,Nat.add_sub_of_le (sum_mono xs hle)]

theorem page_exact (h : valid xs t) (gc : groupCheck xs t g) (pc : pageCheck xs t g p) :
    stores xs (pages xs) (sumTo xs) p := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi act
    rw [pc i hi act]
    exact congrArg (· + 1) (count_from h (group_exact h gc) (Nat.le_of_lt hi)
      (fun j hj => ih j hj (by omega)))

theorem page_complete (h : valid xs t) (gc : groupCheck xs t g)
    (pval : stores xs (pages xs) (sumTo xs) p) : pageCheck xs t g p := by
  intro i hi act
  rw [pval i hi act,count_from h (group_exact h gc) (Nat.le_of_lt hi)
    (fun j hj => pval j (by omega))]

theorem count_ok (h : valid xs t) (gc : groupCheck xs t g) (pc : pageCheck xs t g p)
    (hi : i ≤ xs.length) : count xs t g p i = sumTo xs i :=
  count_from h (group_exact h gc) hi (fun j hj => page_exact h gc pc j (by omega))

theorem fwidth_bound (n : Nat) (h : i ≤ 3*n) :
    i + 1 < 2^(bits n+2) := by
  rw [Nat.pow_add]
  have := bits_up n
  omega

theorem page_flips (h : valid xs t) (gc : groupCheck xs t g) (pc : pageCheck xs t g p)
    (hi : i < xs.length) (he : R xs ∣ i) :
    ∃ j < bits xs.length+2, Tape.flip p (8*i+j) := by
  have g := page_exact h gc pc i hi (begins_iff.mpr he)
  exact Tape.visible g (Nat.succ_pos _) (fwidth_bound xs.length
    (Nat.le_trans (sumTo_le _ _) (Nat.mul_le_mul_left _ (Nat.le_of_lt hi))))

end Blocks.Rank

