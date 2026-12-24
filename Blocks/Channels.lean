import Blocks.Seed

/-!
# Four ordinary rank queries on the original proof digits

There is no extra list symbol, first marker or implicit token. The
first three classes are the ones in SIT.SharpTree. The last locates
printed lines. Zeroes are ordinary counts and all fields are unbiased.
-/
namespace Blocks.Plain
open SIT SIT.Words Blocks.Rank Blocks.Search

inductive Channel where
  | branch | extra | leaf | line
  deriving DecidableEq

def hits : Channel → Digit → Bool
  | .branch, d => [2,4,5,6,7,8,10,11,12].contains d.val
  | .extra, d => [5,6,12].contains d.val
  | .leaf, d => d.val == 1
  | .line, d => d.val == 13

def inc (c : Channel) (d : Digit) : Nat := (hits c d).toNat
def freq (c : Channel) : List Digit → Nat
  | [] => 0
  | d::p => inc c d + freq c p
def front (c : Channel) (p : List Digit) (i : Nat) := freq c (p.take i)
def back (c : Channel) (p : List Digit) (i : Nat) := freq c (p.drop i)

variable {xs p q : List Digit} {h i j k b : Nat} (c : Channel)

theorem inc_le (d : Digit) : inc c d ≤ 1 := by
  unfold inc; cases hits c d <;> decide

theorem tick_null : inc c tick = 0 := by cases c <;> decide

theorem freq_le (p : List Digit) : freq c p ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons d p ih =>
    rw [freq,List.length_cons]
    have := inc_le c d
    omega

theorem freq_nil : freq c [] = 0 := rfl

theorem freq_append (p q : List Digit) : freq c (p ++ q) = freq c p + freq c q := by
  induction p with
  | nil => simp [freq]
  | cons d p ih => rw [List.cons_append,freq,freq,ih,Nat.add_assoc]

theorem freq_reverse (p : List Digit) : freq c p.reverse = freq c p := by
  induction p with
  | nil => rfl
  | cons d p ih => rw [List.reverse_cons,freq_append,ih,freq,freq,freq,Nat.add_zero,Nat.add_comm]

theorem freq_ticks (n : Nat) : freq c (List.replicate n tick) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,freq,tick_null,ih]

theorem front_step (hj : j < p.length) :
    front c p (j+1) = front c p j + inc c p[j] := by
  simp only [front,List.take_succ_eq_append_getElem hj,freq_append,freq,Nat.add_zero]

theorem front_le (p : List Digit) (j : Nat) : front c p j ≤ j :=
  Nat.le_trans (freq_le c _) (by rw [List.length_take]; omega)

theorem back_le (p : List Digit) (j : Nat) : back c p j ≤ p.length :=
  Nat.le_trans (freq_le c _) (by simp [List.length_drop])

theorem back_last (hi : xs.length ≤ i) : back c xs i = 0 := by
  rw [back,List.drop_eq_nil_of_le hi,freq]

theorem front_add (p : List Digit) (i j : Nat) :
    front c p (i+j) = front c p i + front c (p.drop i) j := by
  simp only [front,List.take_add,freq_append]

theorem front_mono (p : List Digit) (h : i ≤ j) : front c p i ≤ front c p j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [front_add]
  exact Nat.le_add_right .. 

theorem front_back (xs : List Digit) (i : Nat) : front c xs i + back c xs i = freq c xs := by
  rw [front,back,← freq_append,List.take_append_drop]

theorem back_mono (xs : List Digit) (h : i ≤ j) : back c xs j ≤ back c xs i := by
  have := front_mono c xs h
  have := front_back c xs i
  have := front_back c xs j
  omega

theorem range (xs : List Digit) (i j : Nat) :
    back c xs i = front c (xs.drop i) j + back c xs (i+j) := by
  rw [back,front,back,← List.drop_drop,← freq_append,List.take_append_drop]

theorem back_add (xs : List Digit) (i j : Nat) :
    back c xs i = (front c xs (i+j) - front c xs i) + back c xs (i+j) := by
  rw [range c xs i j,front_add,Nat.add_sub_cancel_left]

def text (s : Chunk) := digits (proofWord s.lines)

theorem text_length (s : Chunk) : (text s).length = Stream.span s := List.length_map _

theorem positions (p : List Tok) :
    freq .line (digits p) = (p.filter (· == Tok.sep)).length := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    rw [dig_cons,freq,ih,List.filter_cons]; have h : inc .line (toDigit d) = (d == Tok.sep).toNat := by cases d <;> rfl
    rw [h]
    cases d <;> simp [Nat.add_comm]

theorem freq_word (a : Fm) : freq .line (digits (word a)) = 0 := by
  rw [positions,List.filter_eq_nil_iff.mpr (fun d hd => by
    simpa using (show d ≠ Tok.sep from fun e => no_sep a (e ▸ hd)))]
  rfl

theorem freq_proof (p : List Fm) : freq .line (digits (proofWord p)) = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [proofWord,dig_append,dig_cons,freq_append,freq_word,freq,ih,List.length_cons]
    change 0+(1+_) = _
    omega

theorem slot_counts (p : List Digit)
    (h : ∀ d ∈ p, d.val < 13) :
    slots p + freq .leaf p = p.length + freq .branch p + freq .extra p := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    have hh := ih (fun _ hd => h _ (List.mem_cons_of_mem _ hd))
    have e : ∀ d : Digit, d.val < 13 →
        arity d + inc .leaf d = 1 + inc .branch d + inc .extra d := by decide
    have := e d (h d (by simp))
    rw [slots,freq,freq,freq,List.length_cons]
    omega

end Blocks.Plain

