import Blocks.Group

/-!
# Sparse group starts

A group contributes a stored field exactly when it contains a
non-tick. To answer a cut use the last such group starting strictly
before the cut in its page. The rest of the distance consists of ticks.
-/

namespace Blocks.Rank
open Blocks.Search

def begins (u i : Nat) := decide (i%u = 0)

def active (xs : List Digit) (b : Nat) :=
  begins (G xs) b && (List.range xs.length).any fun j =>
    decide (b ≤ j ∧ j < b + G xs ∧ xs[j]? ≠ some tick)

def prev (f : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | i+1 => if f i then some i else prev f i

def fromPage (xs : List Digit) (r b : Nat) :=
  decide (r ≤ b) && active xs b

def lastGroup (xs : List Digit) (r i : Nat) := prev (fromPage xs r) i

variable {f : Nat → Bool} {xs : List Digit} {r i j u t b g : Nat}

theorem begins_iff : begins u i = true ↔ u ∣ i :=
  by rw [begins,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero]

theorem prev_none (h : prev f i = none) (hj : j < i) : f j = false := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [prev] at h
    split at h
    · contradiction
    · rename_i hi
      by_cases h' : j = i
      · subst j; simpa using hi
      · exact ih h (by omega)

theorem prev_some (h : prev f i = some b) :
    b < i ∧ f b = true ∧ ∀ j, b < j → j < i → f j = false := by
  induction i with
  | zero => contradiction
  | succ i ih =>
    rw [prev] at h
    split at h
    · rename_i hi
      cases Option.some.inj h
      exact ⟨Nat.lt_succ_self _,hi,by intros; omega⟩
    · rename_i hi
      obtain ⟨hb,hb',hu⟩ := ih h
      refine ⟨by omega,hb',?_⟩
      intro j hj hj'
      by_cases e : j = i
      · subst j; simpa using hi
      · exact hu j hj (by omega)

theorem active_iff : active xs b = true ↔ G xs ∣ b ∧
    ∃ j, j < xs.length ∧ b ≤ j ∧ j < b+G xs ∧ xs[j]? ≠ some tick := by
  simp only [active,Bool.and_eq_true,List.any_eq_true,List.mem_range,
    begins_iff,decide_eq_true_eq]

theorem page_G (xs : List Digit) : G xs ∣ R xs := page_dvd _
theorem G_pos (xs : List Digit) : 0 < G xs := group_pos _
theorem R_pos (xs : List Digit) : 0 < R xs := page_pos _
theorem piece_G (xs : List Digit) : size xs ∣ G xs := group_dvd _

theorem active_at (hr : R xs ∣ r) (hb : r ≤ b) (hi : b < xs.length)
    (hd : xs[b] ≠ tick) :
    fromPage xs r (aligned (G xs) b) = true := by
  rw [fromPage,Bool.and_eq_true,decide_eq_true_eq,active_iff]
  exact ⟨aligned_ge (G_pos _) (Nat.dvd_trans (page_G _) hr) hb,
    aligned_dvd ..,b,hi,aligned_le ..,aligned_lt (G_pos _) b,
    by rwa [List.getElem?_eq_getElem hi,Ne,Option.some.injEq]⟩

theorem no_group (hr : R xs ∣ r) (hlo : r ≤ i) (hi : i ≤ xs.length)
    (h : lastGroup xs r i = none) :
    sumTo xs i = sumTo xs r + (i-r) := by
  apply tick_span hlo hi
  intro j hj he
  apply Classical.byContradiction
  intro hn
  have act := active_at hr hj (by omega) hn
  have ng := prev_none h (Nat.lt_of_le_of_lt (aligned_le (G xs) _) he)
  rw [act] at ng
  contradiction

theorem last_props (h : lastGroup xs r i = some b) :
    r ≤ b ∧ b < i ∧ active xs b = true := by
  obtain ⟨e,g,_⟩ := prev_some h
  rw [fromPage,Bool.and_eq_true,decide_eq_true_eq] at g
  exact ⟨g.1,e,g.2⟩

theorem after_group (hr : R xs ∣ r) (hi : i ≤ xs.length)
    (h : lastGroup xs r i = some b) :
    sumTo xs i =
      sumTo xs (b+min (G xs) (i-b)) + (i-b-G xs) := by
  obtain ⟨h1,h2,h3⟩ := last_props h
  have g := (active_iff.mp h3).1
  have h0 := G_pos xs
  have eq : i-b-G xs = i-(b+min (G xs) (i-b)) := by omega
  rw [eq]
  apply tick_span (by omega) hi
  intro j hj hji
  apply Classical.byContradiction
  intro hn
  have hx := aligned_lt h0 j
  have hg := aligned_le (G xs) j
  have hl : b < aligned (G xs) j := by omega
  have e := (prev_some h).2.2 _ hl (by omega)
  rw [active_at hr (by omega) (by omega) hn] at e
  contradiction

def rawCount (xs : List Digit) (g b : Nat) :=
  Tape.read g (8*b) (fwidth xs)

def relative (xs : List Digit) (t g r i : Nat) :=
  match lastGroup xs r i with
  | none => i-r
  | some b =>
    rawCount xs g b - 1 + localSum xs t b (min (G xs) (i-b)) + (i-b-G xs)

theorem relative_eq (hv : valid xs t)
    (hr : R xs ∣ r) (hlo : r ≤ i) (hi : i ≤ xs.length)
    (hgood : ∀ b, r ≤ b → b < i → active xs b = true →
      rawCount xs g b = sumTo xs b - sumTo xs r + 1) :
    relative xs t g r i = sumTo xs i - sumTo xs r := by
  unfold relative
  split
  · rename_i h
    rw [no_group hr hlo hi h]
    omega
  · rename_i b h
    obtain ⟨hb,hb',act⟩ := last_props h
    have hbD := Nat.dvd_trans (piece_G xs) (active_iff.mp act).1
    have hen : b + min (G xs) (i-b) ≤ xs.length := by omega
    have sm := sum_mono xs hb
    rw [hgood b hb hb' act,after_group hr hi h,localSum_ok hv hbD hen,
        Nat.add_sub_cancel,Nat.sub_add_comm (Nat.le_trans sm (Nat.le_add_right _ _)),
        Nat.sub_add_comm sm]

end Blocks.Rank

