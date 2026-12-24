import Rank.Thick

/-!
# Arithmetic of bit positions in a possibly nonstandard ordered field

The intended field is the fraction field of the signed integers of an
elementary arithmetic model. The induction principle below is restricted
syntactically to comparisons of terms. It is used in the ambient model,
never in the sparse substructure. Power at a noninteger may be defined
by taking its floor first. Only integer arguments are needed.
-/

namespace Rank

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

inductive Expression (F P : K → K) : (K → K) → Prop where
  | var : Expression F P (fun j => j)
  | val (x : K) : Expression F P (fun _ => x)
  | add {f g} : Expression F P f → Expression F P g →
      Expression F P (fun i => f i + g i)
  | sub {f g} : Expression F P f → Expression F P g →
      Expression F P (fun i => f i - g i)
  | mul {f g} : Expression F P f → Expression F P g →
      Expression F P (fun i => f i * g i)
  | div {f g} : Expression F P f → Expression F P g →
      Expression F P (fun i => f i / g i)
  | mag {f} : Expression F P f → Expression F P (fun i => |f i|)
  | round {f} : Expression F P f → Expression F P (fun i => F (f i))
  | exp {f} : Expression F P f → Expression F P (fun i => P (f i))

structure Binary (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  Z : K → Prop
  fl : K → K
  P : K → K
  zero : Z 0
  one : Z 1
  sub : ∀ {x y}, Z x → Z y → Z (x-y)
  mul : ∀ {x y}, Z x → Z y → Z (x*y)
  discrete : ∀ {x}, Z x → x ≠ 0 → 1 ≤ |x|
  floor_int : ∀ x, Z (fl x)
  floor_le : ∀ x, fl x ≤ x
  floor_gt : ∀ x, x < fl x + 1
  ppos : ∀ j, 0 < P j
  pone : P 1 = 2
  padd : ∀ {i j}, Z i → Z j → P (i+j) = P i * P j
  pint : ∀ {i}, Z i → 0 ≤ i → Z (P i)
  induction : ∀ {f g : K → K}, Expression fl P f → Expression fl P g →
    ∀ {s t}, Z s → Z t → 0 ≤ s → s ≤ t → f s ≤ g s →
      (∀ j, Z j → s ≤ j → j < t → f j ≤ g j → f (j+1) ≤ g (j+1)) → f t ≤ g t

namespace Binary

variable (A : Binary K) {x y i j u : K}

theorem neg (h : A.Z x) : A.Z (-x) := by
  simpa using A.sub A.zero h

theorem add (h : A.Z x) (g : A.Z y) : A.Z (x+y) := by
  simpa using A.sub h (A.neg g)

theorem two : A.Z 2 := by simpa only [one_add_one_eq_two] using A.add A.one A.one

theorem cast (n : ℕ) : A.Z (n : K) := by
  induction n with
  | zero => simpa using A.zero
  | succ n ih => simpa using A.add ih A.one

theorem step (h : A.Z x) (g : A.Z y) (e : x < y) : x+1 ≤ y := by
  have f := A.discrete (A.sub g h) (sub_ne_zero.mpr e.ne')
  rw [abs_of_pos (by linarith : 0 < y-x)] at f
  linarith

theorem floor_eq (h : A.Z y) (l : y ≤ x) (r : x < y+1) : A.fl x = y := by
  rcases lt_trichotomy (A.fl x) y with e|e|e
  · have := A.step (A.floor_int x) h e
    linarith [A.floor_gt x]
  · exact e
  · have := A.step h (A.floor_int x) e
    linarith [A.floor_le x]

theorem floor_fix (h : A.Z x) : A.fl x = x := A.floor_eq h le_rfl (by linarith)

theorem pzero : A.P 0 = 1 := by
  have eq := A.padd A.zero A.one
  rw [zero_add,A.pone] at eq
  linarith

theorem psucc (h : A.Z i) : A.P (i+1) = 2*A.P i := by
  rw [A.padd h A.one,A.pone,mul_comm]

theorem ptwo : A.P 2 = 4 := by
  simpa only [one_add_one_eq_two,A.pone,show (2:K)*2 = 4 by norm_num] using A.psucc A.one

theorem pjump (h : A.Z i) : A.P (i+2) = 4*A.P i := by
  rw [A.padd h A.two,A.ptwo,mul_comm]

theorem psub (h : A.Z i) (g : A.Z j) : A.P (i-j) = A.P i / A.P j := by
  apply (eq_div_iff (A.ppos j).ne').mpr
  rw [← A.padd (A.sub h g) g,sub_add_cancel]

theorem pge (h : A.Z i) (l : 0 ≤ i) : 1 ≤ A.P i := by
  have f := A.discrete (A.pint h l) (A.ppos i).ne'
  rwa [abs_of_pos (A.ppos i)] at f

theorem pmono (h : A.Z i) (g : A.Z j) (l : i ≤ j) : A.P i ≤ A.P j := by
  have f := A.pge (A.sub g h) (by linarith)
  rw [A.psub g h,le_div_iff₀ (A.ppos i),one_mul] at f
  exact f

theorem double (h : A.Z i) (g : A.Z j) (l : i < j) : 2*A.P i ≤ A.P j := by
  rw [← A.psucc h]
  exact A.pmono (A.add h A.one) g (A.step h g l)

theorem pstrict (h : A.Z i) (g : A.Z j) (l : i < j) : A.P i < A.P j := by
  linarith [A.ppos i,A.double h g l]

theorem order (h : A.Z i) (g : A.Z j) : A.P i ≤ A.P j ↔ i ≤ j :=
  ⟨fun e => le_of_not_gt (fun v => (not_le.mpr (A.pstrict g h v)) e),A.pmono h g⟩

end Binary
end Rank
