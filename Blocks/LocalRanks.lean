import Blocks.Pieces

/-!
# Rank inside a group

Reverse prefixes give counts on the right portions of a piece. Subtract
the count for the complementary suffix from the count of its real digits.
This rule treats the incomplete piece exactly like the complete pieces.
-/
namespace Blocks.Plain
open Blocks.Rank

variable {xs : List Digit} {j b k m t : Nat} (c : Channel)

def actual (xs : List Digit) (b : Nat) := min (size xs) (xs.length-b)

def fetch (xs : List Digit) (t b j : Nat) :=
  let p := chunk xs (size xs) b
  if j = 0 then 0
  else if 1 < size xs then get t (size xs) p j
  else inc c (p.headD tick)

def mini (xs : List Digit) (t b j : Nat) :=
  fetch c xs t b (actual xs b) - fetch c xs t b (actual xs b-j)

def completeParts (xs : List Digit) (t b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => completeParts xs t b k + mini c xs t (b+size xs*k) (size xs)

def small (xs : List Digit) (t b m : Nat) :=
  completeParts c xs t b (m/size xs) + mini c xs t (b+aligned (size xs) m) (m%size xs)

theorem fetch_ok (h : valid c xs t) (hb : size xs ∣ b)
    (hj : j ≤ actual xs b) :
    fetch c xs t b j = front c (slab xs (size xs) b) j := by
  have hl : (slab xs (size xs) b).length = actual xs b := by
    rw [slab,List.length_reverse,List.length_take,List.length_drop]; rfl
  by_cases e : j = 0
  · simp [e,fetch,front,freq]
  unfold actual at hj
  have g : chunk xs (size xs) b ∈ parts xs (size xs) :=
    mem_parts.mpr ⟨b,by omega,Nat.mod_eq_zero_of_dvd hb,rfl⟩
  have real : front c (chunk xs (size xs) b) j = front c (slab xs (size xs) b) j := by
    rw [front,chunk,List.take_take,Nat.min_eq_left (by omega),
      List.take_append_of_le_length (by rw [hl]; exact hj)]
    rfl
  rw [← real]
  simp only [fetch,if_neg e]
  split
  · exact value c h (by assumption) g (by omega)
  · rw [show j = 1 by omega]
    have := part_length g
    cases e' : chunk xs (size xs) b with
    | nil => rw [e'] at this; simp at this; omega
    | cons => simp [front,freq]

theorem mini_ok (h : valid c xs t) (hb : size xs ∣ b)
    (hj : j ≤ size xs) (he : b+j ≤ xs.length) :
    mini c xs t b j = front c (xs.drop b) j := by
  let p := (xs.drop b).take (size xs)
  have hl : p.length = actual xs b := by simp only [p,actual,List.length_take,List.length_drop]
  have h' : j ≤ p.length := by rw [hl,actual]; omega
  rw [mini,fetch_ok c h hb (Nat.le_refl _),fetch_ok c h hb (Nat.sub_le _ j)]
  change front c p.reverse _ - front c p.reverse _ = _
  have q : front c p j = front c (xs.drop b) j := by
    simp only [front,p,List.take_take,Nat.min_eq_left hj]
  rw [← q,← hl,front,front,List.take_of_length_le (by simp only [List.length_reverse,Nat.le_refl]),
    List.take_reverse,Nat.sub_sub_self h',freq_reverse,freq_reverse]
  have := front_back c p j
  unfold back at this
  omega

theorem complete_ok (h : valid c xs t) (hb : size xs ∣ b)
    (he : b+size xs*k ≤ xs.length) :
    front c xs (b+size xs*k) = front c xs b + completeParts c xs t b k := by
  induction k with
  | zero => simp [completeParts]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at he ⊢
    rw [front_add c xs (b+size xs*k),ih (by omega),completeParts,
      mini_ok c h (Nat.dvd_add hb (Nat.dvd_mul_right _ _)) (Nat.le_refl _) he,
      Nat.add_assoc]

theorem small_ok (h : valid c xs t) (hb : size xs ∣ b) (he : b+m ≤ xs.length) :
    front c xs (b+m) = front c xs b + small c xs t b m := by
  have lo := Nat.mod_lt m (size_pos xs)
  have g : b+size xs*(m/size xs)+m%size xs = b+m := by rw [Nat.add_assoc,Nat.div_add_mod]
  have k := complete_ok c (k := m/size xs) h hb (by omega)
  rw [← g,front_add c xs (b+size xs*(m/size xs)),k,small,aligned,
    mini_ok c h (Nat.dvd_add hb (Nat.dvd_mul_right _ _)) (Nat.le_of_lt lo) (by omega),
    Nat.add_assoc]

theorem small_back (h : valid c xs t) (hb : size xs ∣ b) (he : b+m ≤ xs.length) :
    back c xs b = small c xs t b m + back c xs (b+m) := by
  rw [back_add c xs b m,small_ok c h hb he,Nat.add_sub_cancel_left]

end Blocks.Plain

