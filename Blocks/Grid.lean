import Blocks.Census

/-!
# Why full group fields suffice

When non-tick letters lie in the first group of each page, every
other group suffix has count zero. This fact is about the specially
aligned positive examples. It is absent from the parser definition.
-/
namespace Blocks.Plain
open Blocks.Rank Blocks.Search

variable {xs p q : List Digit} {d i j b k h : Nat} {c : Channel} {u : Tables}

def Aligned (xs : List Digit) :=
  ∀ i < xs.length, xs[i]? ≠ some tick → i < pageAt xs i + size xs

theorem zero_off (c : Channel)
    (h : ∀ i < p.length, p[i]? = some tick) : freq c p = 0 := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    have e : d = tick := Option.some.inj (h 0 (Nat.succ_pos _))
    rw [freq,e,tick_null,ih (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]

theorem amount_zero (c : Channel) (a : Aligned xs) (hd : G xs ∣ i) (hp : ¬ R xs ∣ i) :
    amount c xs i = 0 := by
  have aug : pageAt xs i + G xs ≤ i := by
    have d := page_loc xs i
    have ne : pageAt xs i ≠ i := fun e => hp (e ▸ d.1)
    have hh : G xs ≤ i - pageAt xs i :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub hd (Nat.dvd_trans (page_G xs) d.1))
    omega
  have e : front c (xs.drop i) (stop xs i-i) = 0 := by
    apply zero_off
    intro j hj
    rw [List.length_take,List.length_drop] at hj
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
    apply Classical.byContradiction
    intro bad
    have z := a (i+j) (by omega) bad
    have l : pageAt xs i ≤ i+j := by omega
    rw [same_page (page_loc xs i).1 l (by have := stop_more xs i; unfold stop at hj; omega)] at z
    have := Nat.le_of_dvd (G_pos xs) (piece_G xs)
    omega
  have y := range c xs i (stop xs i - i)
  rw [Nat.add_sub_of_le (Nat.le_of_lt (stop_more ..)),e,Nat.zero_add] at y
  rw [amount,y,Nat.sub_self]

def ByPage (xs : List Digit) (v : Nat) :=
  ∀ i, v.testBit i = true → ∃ b < xs.length, R xs ∣ b ∧ 8*b ≤ i ∧ i < 8*b+fwidth xs

theorem Test.grid (z : Test c xs u) (a : Aligned xs) :
    ByPage xs u.g ∧ ByPage xs u.p := by
  refine ⟨?_,fun _ h => z.page_set h⟩
  intro i hi
  obtain ⟨b,hb,hg,lo,up,hn⟩ := z.group_set hi
  exact ⟨_,hb,Classical.byContradiction fun he =>
    Nat.ne_of_gt hn (amount_zero c a hg he),lo,up⟩

theorem Test.local_support (z : Test c xs u) (e : u.d.testBit i = true) :
    ∃ p ∈ parts xs (size xs), ∃ j ≤ size xs, ∃ r < cw (size xs),
      i = cw (size xs)*tri (key p) + cw (size xs)*j*key p +
          (cw (size xs)*(tri j+j)+r) := by
  have g := z.dict
  rw [valid] at g
  split at g
  · obtain ⟨p,hp,j,hj,lo,up⟩ := g.2.2 i e
    rw [address_formula] at lo up
    exact ⟨p,hp,j,hj,i-addr (size xs) (key p) j,
      by rw [address_formula]; omega,by rw [address_formula]; omega⟩
  · rw [g,Tape.bit_zero] at e; contradiction

end Blocks.Plain

