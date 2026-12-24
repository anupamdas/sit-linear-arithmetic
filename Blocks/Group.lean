import Blocks.Directory

/-!
# Adding local counts and rounding the nested partitions

The final piece contributes only its real digits. The rule used at
h=1 is direct lookup of the arity of the single digit.
-/
namespace Blocks.Rank
open Blocks.Search

def aligned (u i : Nat) := u*(i/u)
def rounded (u n : Nat) := u*((n+u-1)/u)
def group (e : Nat) := rounded (piece e) (e+3)
def page (e : Nat) := rounded (group e) (2^(e/2))
def fwidth (xs : List Digit) := bits xs.length + 3
def G (xs : List Digit) := group (bits xs.length)
def R (xs : List Digit) := page (bits xs.length)

variable {xs : List Digit} {x u i j k b h e m n t : Nat}

theorem aligned_le (u i : Nat) : aligned u i ≤ i := Nat.mul_div_le _ _
theorem aligned_dvd (u i : Nat) : u ∣ aligned u i := Nat.dvd_mul_right _ _
theorem aligned_lt (hu : 0 < u) (i : Nat) : i < aligned u i + u := by
  have := Nat.div_add_mod i u
  have := Nat.mod_lt i hu
  unfold aligned
  omega

theorem aligned_ge (hu : 0 < u) (hb : u ∣ b) (hi : b ≤ i) :
    b ≤ aligned u i := by
  obtain ⟨d,rfl⟩ := hb
  exact Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hu).mpr
    (by rw [Nat.mul_comm]; exact hi))

theorem aligned_eq (_hu : 0 < u) (hb : u ∣ b) (hi : b ≤ i) (he : i < b+u) :
    aligned u i = b := by
  obtain ⟨d,rfl⟩ := hb
  have h : i/u = d := Nat.div_eq_of_lt_le
    (by rwa [Nat.mul_comm]) (by rw [Nat.succ_mul,Nat.mul_comm d]; exact he)
  rw [aligned,h]

theorem rounded_le (hu : 0 < u) (n : Nat) : rounded u n < n+u := by
  have := aligned_le u (n+u-1)
  unfold rounded
  unfold aligned at *
  omega

theorem le_rounded (hu : 0 < u) (n : Nat) : n ≤ rounded u n := by
  have := aligned_lt hu (n+u-1)
  unfold rounded
  unfold aligned at *
  omega

theorem group_ge (e : Nat) : e+3 ≤ group e := le_rounded (piece_pos e) _
theorem group_pos (e : Nat) : 0 < group e := Nat.lt_of_lt_of_le (by omega) (group_ge e)
theorem group_dvd (e : Nat) : piece e ∣ group e := Nat.dvd_mul_right _ _
theorem page_dvd (e : Nat) : group e ∣ page e := Nat.dvd_mul_right _ _
theorem page_bounds (e : Nat) :
    2^(e/2) ≤ page e ∧ page e < 2^(e/2)+group e :=
  ⟨le_rounded (group_pos e) _,rounded_le (group_pos e) _⟩
theorem page_pos (e : Nat) : 0 < page e :=
  Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (page_bounds e).1
theorem group_page (e : Nat) : group e ≤ page e := Nat.le_of_dvd (page_pos e) (page_dvd e)

theorem sum_add (p : List Digit) (i j : Nat) :
    sumTo p (i+j) = sumTo p i + sumTo (p.drop i) j := by
  simp only [sumTo,List.take_add,slots_append]

theorem sum_mono (xs : List Digit) (h : i ≤ j) : sumTo xs i ≤ sumTo xs j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_add]
  exact Nat.le_add_right _ _

theorem tick_span (hs : b ≤ i) (he : i ≤ xs.length)
    (tickOnly : ∀ j, b ≤ j → (hj : j < i) → xs[j]'(by omega) = tick) :
    sumTo xs i = sumTo xs b + (i-b) := by
  induction i with
  | zero => rw [show b = 0 by omega]; simp
  | succ i ih =>
    by_cases h : b ≤ i
    · have hv := ih h (by omega) (fun j lo hi => tickOnly j lo (by omega))
      rw [sumTo_step he,tickOnly _ h (Nat.lt_succ_self _),show arity tick = 1 by rfl]
      omega
    · rw [show b = i+1 by omega]; simp

def mini (xs : List Digit) (t b j : Nat) :=
  let p := window xs (size xs) b
  if j = 0 then 0
  else if 1 < size xs then get t (size xs) p j - 1
  else arity (p.headD tick)

theorem size_pos (xs : List Digit) : 0 < size xs := piece_pos _

theorem mini_ok (h : valid xs t) (hb : size xs ∣ b)
    (hj : j ≤ size xs) (he : b+j ≤ xs.length) :
    mini xs t b j = sumTo (xs.drop b) j := by
  by_cases e : j = 0
  · simp [e,mini,sumTo_zero]
  have g : window xs (size xs) b ∈ pieces xs (size xs) :=
    mem_pieces.mpr ⟨b,by omega,Nat.mod_eq_zero_of_dvd hb,rfl⟩
  have real : sumTo (window xs (size xs) b) j = sumTo (xs.drop b) j := by
    rw [sumTo,window,List.take_take,Nat.min_eq_left hj,
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rfl
  rw [← real]
  simp only [mini,if_neg e]
  split
  · rw [value h (by assumption) g hj,Nat.add_sub_cancel]
  · have j1 : j = 1 := by omega
    rw [j1]
    have := plen g
    cases e' : window xs (size xs) b with
    | nil => rw [e'] at this; simp at this; omega
    | cons => simp [sumTo,slots]

def full (xs : List Digit) (t b : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => full xs t b k + mini xs t (b+size xs*k) (size xs)

def localSum (xs : List Digit) (t b m : Nat) :=
  full xs t b (m/size xs) + mini xs t (b+aligned (size xs) m) (m%size xs)

theorem full_ok (h : valid xs t) (hb : size xs ∣ b)
    (he : b+size xs*k ≤ xs.length) :
    sumTo xs (b+size xs*k) = sumTo xs b + full xs t b k := by
  induction k with
  | zero => simp [full]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at he ⊢
    rw [sum_add xs (b+size xs*k),ih (by omega),full,
      mini_ok h (Nat.dvd_add hb (Nat.dvd_mul_right _ _)) (Nat.le_refl _) he,
      Nat.add_assoc]

theorem localSum_ok (h : valid xs t) (hb : size xs ∣ b) (he : b+m ≤ xs.length) :
    sumTo xs (b+m) = sumTo xs b + localSum xs t b m := by
  have small := Nat.mod_lt m (size_pos xs)
  have g : b+size xs*(m/size xs)+m%size xs = b+m := by rw [Nat.add_assoc,Nat.div_add_mod]
  have k := full_ok (k := m/size xs) h hb (by omega)
  rw [← g,sum_add xs (b+size xs*(m/size xs)),k,localSum,aligned,
    mini_ok h (Nat.dvd_add hb (Nat.dvd_mul_right _ _)) (Nat.le_of_lt small) (by omega),
    Nat.add_assoc]

end Blocks.Rank

