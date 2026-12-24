import Blocks.Cutoff

/-!
# Pairing, finite strings and field addresses

No estimates with real logarithms. Heights and capacities are kept
as integer inequalities. The internal digit 14 denotes the empty list.
-/

namespace Blocks.Rank
open Blocks.Search

abbrev Digit := Fin 15

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n + 1

def pair (x y : Nat) := tri (x+y)+y

variable {x y i j n m u v : Nat}

theorem two_tri (n : Nat) : 2*tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri,Nat.mul_add,Nat.mul_add,ih]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem tri_quot (n : Nat) : tri n = n*(n+1)/2 := by
  rw [← two_tri,Nat.mul_div_cancel_left _ (by decide)]

theorem tri_mono (h : x ≤ y) : tri x ≤ tri y := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => rw [tri]; omega

theorem pair_mono (h : x ≤ y) (e : i ≤ j) : pair x i ≤ pair y j :=
  Nat.add_le_add (tri_mono (Nat.add_le_add h e)) e

theorem tri_step (x : Nat) : tri (x+1) = tri x+x+1 := rfl

theorem pair_band (x i : Nat) : tri (x+i) ≤ pair x i ∧ pair x i < tri (x+i+1) := by
  rw [pair,tri_step]
  omega

theorem pair_inj (h : pair x i = pair y j) : x = y ∧ i = j := by
  have e : x+i = y+j := by
    have s := pair_band x i
    have t := pair_band y j
    rcases Nat.lt_trichotomy (x+i) (y+j) with w|w|w
    · have := tri_mono (x := _+1) w; omega
    · exact w
    · have := tri_mono (x := _+1) w; omega
  rw [pair,pair,e] at h
  omega

theorem pair_formula (x i : Nat) :
    pair x i = tri x + i*x + (tri i + i) := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [pair,Nat.mul_add,Nat.mul_add 2 (_+_) (_+_),
      Nat.mul_add 2 (tri x),Nat.mul_add 2 (tri i),two_tri,two_tri,two_tri]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  rw [Nat.mul_comm x i]
  omega

theorem pair_step (x i : Nat) : pair x (i+1) = pair x i + x + i + 2 := by
  rw [pair,pair,← Nat.add_assoc x i 1,tri_step]
  omega

theorem pair_advance (x : Nat) (d : Digit) :
    x+152 ≤ pair x (16+d.val) := by
  have e := pair_mono (Nat.le_refl x) (Nat.le_add_right 16 d.val)
  have h := Nat.mul_le_mul_right x (by decide : 1 ≤ 16)
  rw [Nat.one_mul] at h
  apply Nat.le_trans _ e
  rw [pair_formula,show tri 16 = 136 by rfl]
  omega

theorem pair_lower (x : Nat) (d : Digit) :
    (x+16)^2 ≤ 2*(pair x (16+d.val)+16) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (pair_mono (Nat.le_refl x) (Nat.le_add_right 16 d.val)) 16))
  rw [Nat.pow_two,pair,Nat.mul_add 2,Nat.mul_add 2,two_tri]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm x 16]
  omega

theorem pair_upper (x : Nat) (d : Digit) :
    2*(pair x (16+d.val)+33) ≤ (x+33)^2 := by
  have h := d.isLt
  apply Nat.le_trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (pair_mono (Nat.le_refl x) (show 16+d.val ≤ 30 by omega)) 33))
  rw [Nat.pow_two,pair,Nat.mul_add 2,Nat.mul_add 2,two_tri]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm x 30,Nat.mul_comm x 33]
  omega

theorem pair_spread {d e : Digit} (x : Nat) (he : d < e) :
    pair x (16+d.val) + 18 ≤ pair x (16+e.val) := by
  have g : d.val < e.val := he
  have h := pair_mono (Nat.le_refl x) (show 16+d.val+1 ≤ 16+e.val by omega)
  rw [pair_step] at h
  omega

theorem pair_offset (x i : Nat) (hi : 152*i ≤ x) :
    pair x i < (x+33)^2 := by
  have t : 4*i ≤ x := by omega
  have e : 4*(x+i+1) ≤ 5*(x+1) := by omega
  have g := Nat.mul_le_mul e e
  have eq : 16*((x+i+1)*(x+i+1)) ≤ 25*((x+1)*(x+1)) := by
    calc
      _ = 4*(x+i+1)*(4*(x+i+1)) := by rw [show 16 = 4*4 by rfl]; ac_rfl
      _ ≤ _ := g
      _ = _ := by rw [show 25 = 5*5 by rfl]; ac_rfl
  have v := Nat.mul_le_mul_right (x+i+1) (Nat.le_add_right (x+i) 1)
  have hh : 2*tri (x+i) ≤ (x+i+1)*(x+i+1) := by rw [two_tri]; exact v
  rw [pair,Nat.pow_two]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,
    Nat.mul_comm x 33] at eq hh ⊢
  omega

/-- Recursion in last-to-first order. In key the list supplied by
the scanner is reversed before this recursion. -/
def run (x : Nat) : List Digit → Nat
  | [] => x
  | d::p => pair (run x p) (16+d.val)

def key (p : List Digit) := run 0 p.reverse

theorem run_append (x : Nat) (p q : List Digit) :
    run x (p ++ q) = run (run x q) p := by
  induction p with
  | nil => rfl
  | cons d p ih => rw [List.cons_append,run,run,ih]

theorem key_append (p q : List Digit) :
    key (p ++ q) = run (key p) q.reverse := by
  rw [key,key,List.reverse_append,run_append]

theorem key_snoc (p : List Digit) (d : Digit) :
    key (p ++ [d]) = pair (key p) (16+d.val) := by
  rw [key_append]
  rfl

theorem run_linear (p : List Digit) : 152*p.length ≤ run 0 p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons d p ih =>
    rw [List.length_cons,Nat.mul_succ,run]
    exact Nat.le_trans (Nat.add_le_add_right ih _) (pair_advance _ _)

theorem key_linear (p : List Digit) : 152*p.length ≤ key p := by
  simpa only [List.length_reverse,key] using run_linear p.reverse

theorem run_inj {p q : List Digit} (h : run 0 p = run 0 q) : p = q := by
  have nonempty (d : Digit) (p : List Digit) : 0 < run 0 (d::p) := by
    rw [run]; have := pair_advance (run 0 p) d; omega
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons d q => exact False.elim (Nat.ne_of_gt (nonempty d q) h.symm)
  | cons d p ih =>
    cases q with
    | nil => exact False.elim (Nat.ne_of_gt (nonempty d p) h)
    | cons e q =>
      have ⟨a,b⟩ := pair_inj h
      rw [ih a,show d = e from Fin.ext (Nat.add_left_cancel b)]

theorem key_inj {p q : List Digit} (h : key p = key q) : p = q := by
  have a : p.reverse = q.reverse := run_inj h
  simpa using congrArg List.reverse a

end Blocks.Rank

