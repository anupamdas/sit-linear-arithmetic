import Blocks.Tape

/-!
# The arity dictionary

A piece is a chunk of h digits starting at a multiple of h in the
reverse scan, filled with ticks past the real end. The tester demands
exactly the local prefix updates. We prove construction and uniqueness,
as well as a necessary transition in each occupied field.
-/
namespace Blocks.Rank
open Blocks.Search

def tick : Digit := ⟨0,by decide⟩
def nilD : Digit := ⟨14,by decide⟩
def consD : Digit := ⟨13,by decide⟩

def arity (d : Digit) : Nat :=
  match d.val with
  | 1 | 14 => 0
  | 0 | 3 | 9 => 1
  | 5 | 6 | 12 => 3
  | _ => 2

def slots : List Digit → Nat
  | [] => 0
  | d::p => arity d + slots p

def sumTo (p : List Digit) (j : Nat) := slots (p.take j)

theorem arity_le (d : Digit) : arity d ≤ 3 := by
  unfold arity
  split <;> decide

theorem slots_le (p : List Digit) : slots p ≤ 3*p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons d p ih =>
    rw [slots,List.length_cons]
    have := arity_le d
    omega

theorem slots_append (p q : List Digit) :
    slots (p ++ q) = slots p + slots q := by
  induction p with
  | nil => simp [slots]
  | cons d p ih => rw [List.cons_append,slots,slots,ih,Nat.add_assoc]

variable {p q xs : List Digit} {i j h b t : Nat}

theorem sumTo_zero (xs : List Digit) : sumTo xs 0 = 0 := rfl
theorem sumTo_step (hj : j < p.length) :
    sumTo p (j+1) = sumTo p j + arity p[j] := by
  simp only [sumTo,List.take_succ_eq_append_getElem hj,slots_append,slots,Nat.add_zero]

theorem sumTo_le (p : List Digit) (j : Nat) : sumTo p j ≤ 3*j := by
  have := slots_le (p.take j)
  rw [List.length_take] at this
  unfold sumTo
  omega

def window (xs : List Digit) (h b : Nat) :=
  ((xs.drop b) ++ List.replicate h tick).take h

theorem window_length (xs : List Digit) (h b : Nat) :
    (window xs h b).length = h := by
  simp [window,List.length_take]

theorem in_window (hh : j < h) (hreal : b+j < xs.length) :
    (window xs h b)[j]'(by rw [window_length]; exact hh) = xs[b+j] := by
  unfold window
  rw [List.getElem_take,List.getElem_append_left (by rw [List.length_drop]; omega),
      List.getElem_drop]

def pieces (xs : List Digit) (h : Nat) :=
  ((List.range xs.length).filter fun b => decide (b%h = 0)).map (window xs h)

theorem mem_pieces : p ∈ pieces xs h ↔
    ∃ b < xs.length, b%h = 0 ∧ window xs h b = p := by
  simp [pieces,and_assoc]

theorem plen (hp : p ∈ pieces xs h) : p.length = h := by
  obtain ⟨_,_,_,rfl⟩ := mem_pieces.mp hp
  exact window_length .. 

def size (xs : List Digit) := piece (bits xs.length)
def field (h : Nat) (p : List Digit) (j : Nat) : Tape.Cell :=
  ⟨addr h (key p) j,cw h,sumTo p j + 1⟩

def fields (xs : List Digit) (h : Nat) :=
  (pieces xs h).flatMap (fun p => (List.range (h+1)).map (field h p))

theorem field_mem {c : Tape.Cell} :
    c ∈ fields xs h ↔ ∃ p ∈ pieces xs h, ∃ j ≤ h, field h p j = c := by
  simp [fields,Nat.lt_succ_iff]

theorem sum_fits (p : List Digit) (hj : j ≤ h) : sumTo p j + 1 < 2^bits (3*h+1) := by
  have := sumTo_le p j
  exact Nat.lt_of_le_of_lt (by omega) (bits_up _)

theorem compatible (p q : List Digit) (h i j : Nat) :
    Tape.Separated (field h p i) (field h q j) := by
  by_cases he : key p ≠ key q ∨ i ≠ j
  · exact .inr (entries_disjoint he)
  have g := key_inj (Classical.byContradiction (fun e => he (.inl e)))
  have f : i = j := Classical.byContradiction (fun e => he (.inr e))
  rw [g,f]
  exact .inl rfl

theorem good (hh : 1 < size xs) : Tape.Good xs.length (fields xs (size xs)) := by
  constructor
  · intro c hc
    obtain ⟨p,hp,j,hj,rfl⟩ := field_mem.mp hc
    have hl := plen hp
    have hl' : j ≤ p.length := by rw [hl]; exact hj
    have endpos := cap hh hl hl'
    rw [hl] at endpos
    exact ⟨endpos,Nat.lt_of_lt_of_le (sum_fits p hj)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩
  · intro a ha b hb
    obtain ⟨p,_,i,_,rfl⟩ := field_mem.mp ha
    obtain ⟨q,_,j,_,rfl⟩ := field_mem.mp hb
    exact compatible .. 

def get (t h : Nat) (p : List Digit) (j : Nat) :=
  Tape.read t (addr h (key p) j) (cw h)

def row (t h : Nat) (p : List Digit) :=
  get t h p 0 = 1 ∧ ∀ j, (hj : j < p.length) →
    get t h p (j+1) = get t h p j + arity p[j]

def occupied (xs : List Digit) (h i : Nat) :=
  ∃ p ∈ pieces xs h, ∃ j ≤ h,
    addr h (key p) j ≤ i ∧ i < addr h (key p) j + cw h

def valid (xs : List Digit) (t : Nat) :=
  if 1 < size xs then
    t < 2^xs.length ∧
    (∀ p ∈ pieces xs (size xs), row t (size xs) p) ∧
    (∀ i, t.testBit i = true → occupied xs (size xs) i)
  else t = 0

def dictionary (xs : List Digit) :=
  if 1 < size xs then Tape.pack xs.length (fields xs (size xs)) else 0

theorem read_dictionary (hh : 1 < size xs) (hp : p ∈ pieces xs (size xs))
    (hj : j ≤ size xs) : get (dictionary xs) (size xs) p j = sumTo p j + 1 := by
  rw [dictionary,if_pos hh]
  exact Tape.read_pack (good hh) (field_mem.mpr ⟨p,hp,j,hj,rfl⟩)

theorem exists_valid (xs : List Digit) : valid xs (dictionary xs) := by
  by_cases hh : 1 < size xs
  · rw [valid,if_pos hh]
    refine ⟨by rw [dictionary,if_pos hh]; exact Tape.pack_lt ..,?_,?_⟩
    · intro p hp
      constructor
      · rw [read_dictionary hh hp (Nat.zero_le _),sumTo_zero]
      · intro j hj
        have := plen hp
        rw [read_dictionary hh hp (by omega),read_dictionary hh hp (by omega),sumTo_step hj]
        omega
    · intro i he
      rw [dictionary,if_pos hh] at he
      obtain ⟨c,hc,g⟩ := Tape.source he
      obtain ⟨p,hp,j,hj,rfl⟩ := field_mem.mp hc
      exact ⟨p,hp,j,hj,g⟩
  · rw [valid,if_neg hh,dictionary,if_neg hh]

theorem value (hv : valid xs t) (hh : 1 < size xs)
    (hp : p ∈ pieces xs (size xs)) (hj : j ≤ size xs) :
    get t (size xs) p j = sumTo p j + 1 := by
  rw [valid,if_pos hh] at hv
  have h := hv.2.1 _ hp
  induction j with
  | zero => exact h.1
  | succ j ih =>
    have hlt : j < p.length := by have := plen hp; omega
    rw [h.2 _ hlt,ih (by omega),sumTo_step hlt]
    omega

theorem unique (hv : valid xs t) : t = dictionary xs := by
  by_cases hh : 1 < size xs
  · have g := exists_valid xs
    have hd := hv
    rw [valid,if_pos hh] at hd g
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : occupied xs (size xs) i
    · obtain ⟨p,hp,j,hj,hlo,hhi⟩ := e
      let u := addr (size xs) (key p) j
      have h : i-u < cw (size xs) := by unfold u; omega
      have he := (value hv hh hp hj).trans (read_dictionary hh hp hj).symm
      have b := congrArg (fun x : Nat => x.testBit (i-u)) he
      simp only [get,Tape.bit_read _ _ h] at b
      unfold u at b
      rwa [Nat.add_sub_of_le hlo] at b
    · have no (x : Nat) (a : ∀ j, x.testBit j = true → occupied xs (size xs) j) :
          x.testBit i = false := by
        cases h : x.testBit i
        · rfl
        · exact False.elim (e (a i h))
      rw [no _ hd.2.2,no _ g.2.2]
  · rw [valid,if_neg hh] at hv
    rw [hv,dictionary,if_neg hh]

/-- A transition inside each occupied field. The tape may also be
embedded at a fixed global bit offset. -/
theorem row_flips (hv : valid xs t) (hh : 1 < size xs)
    (hp : p ∈ pieces xs (size xs)) (hj : j ≤ size xs) :
    ∃ k < bits (3*size xs+1), Tape.flip t (addr (size xs) (key p) j + k) :=
  Tape.visible (value hv hh hp hj) (Nat.succ_pos _) (sum_fits p hj)

end Blocks.Rank

