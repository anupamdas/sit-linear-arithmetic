import Blocks.Channels

/-!
# Suffix counts for the actual short parts

Form the parts at multiples of their width in printed order. Read
each from right to left and then extend it by ticks. In particular
the last piece starts with an ordinary printed separator. A key is
the ordinary nested pair of its digits. Fields store the actual count
of the selected token class. No presence bits are needed.
-/
namespace Blocks.Plain
open Blocks.Rank Blocks.Search
variable {p q xs : List Digit} {i j h b t : Nat}

def slab (xs : List Digit) (h b : Nat) := ((xs.drop b).take h).reverse

def chunk (xs : List Digit) (h b : Nat) :=
  (slab xs h b ++ List.replicate h tick).take h

theorem chunk_length (xs : List Digit) (h b : Nat) :
    (chunk xs h b).length = h := by
  simp [chunk,List.length_take]

def parts (xs : List Digit) (h : Nat) :=
  ((List.range xs.length).filter fun b => decide (b%h = 0)).map (chunk xs h)

theorem mem_parts : p ∈ parts xs h ↔
    ∃ b < xs.length, b%h = 0 ∧ chunk xs h b = p := by
  simp [parts,and_assoc]

theorem part_length (hp : p ∈ parts xs h) : p.length = h := by
  obtain ⟨_,_,_,rfl⟩ := mem_parts.mp hp
  exact chunk_length .. 

variable (c : Channel)
def field (h : Nat) (p : List Digit) (j : Nat) : Tape.Cell :=
  ⟨addr h (key p) j,cw h,front c p j⟩

def fields (xs : List Digit) (h : Nat) :=
  (parts xs h).flatMap (fun p => (List.range (h+1)).map (field c h p))

theorem field_mem {z : Tape.Cell} :
    z ∈ fields c xs h ↔ ∃ p ∈ parts xs h, ∃ j ≤ h, field c h p j = z := by
  simp [fields,Nat.lt_succ_iff]

theorem sum_fits (p : List Digit) (hj : j ≤ h) : front c p j < 2^bits (3*h+1) := by
  have := front_le c p j
  exact Nat.lt_of_le_of_lt (by omega) (bits_up _)

theorem compatible (p q : List Digit) (h i j : Nat) :
    Tape.Separated (field c h p i) (field c h q j) := by
  by_cases he : key p ≠ key q ∨ i ≠ j
  · exact .inr (entries_disjoint he)
  have g := key_inj (Classical.byContradiction (fun e => he (.inl e)))
  have f : i = j := Classical.byContradiction (fun e => he (.inr e))
  rw [g,f]
  exact .inl rfl

theorem good (hh : 1 < size xs) : Tape.Good xs.length (fields c xs (size xs)) := by
  constructor
  · intro z hc
    obtain ⟨p,hp,j,hj,rfl⟩ := (field_mem c).mp hc
    have hl := part_length hp
    have hl' : j ≤ p.length := by rw [hl]; exact hj
    have endpos := cap hh hl hl'
    rw [hl] at endpos
    exact ⟨endpos,Nat.lt_of_lt_of_le (sum_fits c p hj)
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩
  · intro a ha b hb
    obtain ⟨p,_,i,_,rfl⟩ := (field_mem c).mp ha
    obtain ⟨q,_,j,_,rfl⟩ := (field_mem c).mp hb
    exact compatible c .. 

def get (t h : Nat) (p : List Digit) (j : Nat) :=
  Tape.read t (addr h (key p) j) (cw h)

def row (t h : Nat) (p : List Digit) :=
  get t h p 0 = 0 ∧ ∀ j, (hj : j < p.length) →
    get t h p (j+1) = get t h p j + inc c p[j]

def footprint (xs : List Digit) (h i : Nat) :=
  ∃ p ∈ parts xs h, ∃ j ≤ h,
    addr h (key p) j ≤ i ∧ i < addr h (key p) j + cw h

def valid (xs : List Digit) (t : Nat) :=
  if 1 < size xs then
    t < 2^xs.length ∧
    (∀ p ∈ parts xs (size xs), row c t (size xs) p) ∧
    (∀ i, t.testBit i = true → footprint xs (size xs) i)
  else t = 0

def dictionary (xs : List Digit) :=
  if 1 < size xs then Tape.pack xs.length (fields c xs (size xs)) else 0

theorem read_dictionary (hh : 1 < size xs) (hp : p ∈ parts xs (size xs))
    (hj : j ≤ size xs) : get (dictionary c xs) (size xs) p j = front c p j := by
  rw [dictionary,if_pos hh]
  exact Tape.read_pack (good c hh) ((field_mem c).mpr ⟨p,hp,j,hj,rfl⟩)

theorem exists_valid (xs : List Digit) : valid c xs (dictionary c xs) := by
  by_cases hh : 1 < size xs
  · rw [valid,if_pos hh]
    refine ⟨by rw [dictionary,if_pos hh]; exact Tape.pack_lt ..,?_,?_⟩
    · intro p hp
      constructor
      · rw [read_dictionary c hh hp (Nat.zero_le _),show front c p 0 = 0 from rfl]
      · intro j hj
        have := part_length hp
        rw [read_dictionary c hh hp (by omega),read_dictionary c hh hp (by omega),front_step c hj]
    · intro i he
      rw [dictionary,if_pos hh] at he
      obtain ⟨z,hc,g⟩ := Tape.source he
      obtain ⟨p,hp,j,hj,rfl⟩ := (field_mem c).mp hc
      exact ⟨p,hp,j,hj,g⟩
  · rw [valid,if_neg hh,dictionary,if_neg hh]

theorem value (hv : valid c xs t) (hh : 1 < size xs)
    (hp : p ∈ parts xs (size xs)) (hj : j ≤ size xs) :
    get t (size xs) p j = front c p j := by
  rw [valid,if_pos hh] at hv
  have h := hv.2.1 _ hp
  induction j with
  | zero => exact h.1
  | succ j ih =>
    have hlt : j < p.length := by have := part_length hp; omega
    rw [h.2 _ hlt,ih (by omega),front_step c hlt]

theorem unique (hv : valid c xs t) : t = dictionary c xs := by
  by_cases hh : 1 < size xs
  · have g := exists_valid c xs
    have hd := hv
    rw [valid,if_pos hh] at hd g
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases e : footprint xs (size xs) i
    · obtain ⟨p,hp,j,hj,hlo,hhi⟩ := e
      let u := addr (size xs) (key p) j
      have h : i-u < cw (size xs) := by unfold u; omega
      have he := (value c hv hh hp hj).trans (read_dictionary c hh hp hj).symm
      have b := congrArg (fun x : Nat => x.testBit (i-u)) he
      simp only [get,Tape.bit_read _ _ h] at b
      unfold u at b
      rwa [Nat.add_sub_of_le hlo] at b
    · have no (x : Nat) (a : ∀ j, x.testBit j = true → footprint xs (size xs) j) :
          x.testBit i = false := by
        cases h : x.testBit i
        · rfl
        · exact False.elim (e (a i h))
      rw [no _ hd.2.2,no _ g.2.2]
  · rw [valid,if_neg hh] at hv
    rw [hv,dictionary,if_neg hh]


theorem changeAt (hv : valid c xs t) (hh : 1 < size xs)
    (hp : p ∈ parts xs (size xs)) (hj : j ≤ size xs) (positive : 0 < front c p j) :
    ∃ k < bits (3*size xs+1), Tape.flip t (addr (size xs) (key p) j + k) :=
  Tape.visible (value c hv hh hp hj) positive (sum_fits c p hj)

end Blocks.Plain
