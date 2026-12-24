import SIT.Standard

/-!
# Functional arithmetic in a model of the relational base

The functional operations below are obtained by choosing the unique
outputs of the two ternary graphs. Their laws apply throughout the
model, including outside its standard initial segment.
-/

namespace SIT.Semantics

variable {D : Type}

structure RingOps (M : Str D) extends Standard M where
  addFn : D → D → D
  mulFn : D → D → D
  add_iff (x y z : D) : M.add x y z ↔ addFn x y = z
  mul_iff (x y z : D) : M.mul x y z ↔ mulFn x y = z
  succ_iff (x y : D) : M.succ x y ↔ addFn x (emb 1) = y
  add_zero (x : D) : addFn x (emb 0) = x
  mul_one (x : D) : mulFn x (emb 1) = x
  mul_zero (x : D) : mulFn x (emb 0) = emb 0
  add_comm (x y : D) : addFn x y = addFn y x
  mul_comm (x y : D) : mulFn x y = mulFn y x
  add_assoc (x y z : D) : addFn (addFn x y) z = addFn x (addFn y z)
  mul_assoc (x y z : D) : mulFn (mulFn x y) z = mulFn x (mulFn y z)
  mul_add (x y z : D) : mulFn x (addFn y z) = addFn (mulFn x y) (mulFn x z)
  le_iff (x y : D) : M.le x y ↔ ∃ z, addFn x z = y
  least (x : D) : M.le (emb 0) x
  refl (x : D) : M.le x x
  antisymm {x y : D} : M.le x y → M.le y x → x = y
  add_le (x y z : D) : M.le (addFn x z) (addFn y z) ↔ M.le x y
  mul_le (x y z : D) (hz : z ≠ emb 0) : M.le (mulFn x z) (mulFn y z) ↔ M.le x y
  discrete {x y : D} : ¬ M.le x y → M.le (addFn y (emb 1)) x

namespace RingModel
variable {M : Str D}

private theorem openLaw (h : M.Models Arithmetic.base) (a : Fm)
    (mem : Arithmetic.close a ∈ Arithmetic.base) (σ : Val D) : M.sat σ a := by
  have aux (xs : List Nat) : M.sat σ (xs.foldr Form.all a) → M.sat σ a := by
    induction xs with
    | nil => exact fun h => h
    | cons x xs ih =>
      intro h'
      have he : set σ x (σ x) = σ := by
        funext k
        by_cases hk : k = x
        · subst k; simp
        · simp [hk]
      apply ih
      simpa only [he] using h' (σ x)
  exact aux (List.range 7) (h _ mem σ)

private def row (a b c d e f g : D) : Val D
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

open Form (imp iff ex neg)
private def E (x y : Nat) : Fm := .atom (.eq x y)
private def Z (x : Nat) : Fm := .atom (.zero x)
private def S (x y : Nat) : Fm := .atom (.succ x y)
private def A (x y z : Nat) : Fm := .atom (.add x y z)
private def B (x y z : Nat) : Fm := .atom (.mul x y z)
private def L (x y : Nat) : Fm := .atom (.le x y)

private theorem totalAdd (h : M.Models Arithmetic.base) (x y : D) :
    ∃ z, M.add x y z := by
  have p := openLaw h (ex 2 (A 0 1 2)) (by decide) (row x y x x x x x)
  simpa [Str.sat_ex, A, Str.sat, Str.atomic, set, row] using p

private theorem totalMul (h : M.Models Arithmetic.base) (x y : D) :
    ∃ z, M.mul x y z := by
  have p := openLaw h (ex 2 (B 0 1 2)) (by decide) (row x y x x x x x)
  simpa [Str.sat_ex, B, Str.sat, Str.atomic, set, row] using p

private theorem uniqAdd (h : M.Models Arithmetic.base) {x y z w : D} :
    M.add x y z → M.add x y w → z = w :=
  openLaw h (imp (A 0 1 2) (imp (A 0 1 3) (E 2 3))) (by decide) (row x y z w x x x)

private theorem uniqMul (h : M.Models Arithmetic.base) {x y z w : D} :
    M.mul x y z → M.mul x y w → z = w :=
  openLaw h (imp (B 0 1 2) (imp (B 0 1 3) (E 2 3))) (by decide) (row x y z w x x x)

end RingModel

open RingModel
open Form (imp neg iff ex)

/-- Recover the functions on the entire domain by the existence and
    uniqueness clauses of the finite base. -/
noncomputable def ringOps [Nonempty D] {M : Str D}
    (h : M.Models Arithmetic.base) : RingOps M := by
  let s := standard h
  let add := fun x y : D => Classical.choose (totalAdd h x y)
  let mul := fun x y : D => Classical.choose (totalMul h x y)
  have ha (x y : D) : M.add x y (add x y) := Classical.choose_spec (totalAdd h x y)
  have hm (x y : D) : M.mul x y (mul x y) := Classical.choose_spec (totalMul h x y)
  have addGraph (x y z : D) : M.add x y z ↔ add x y = z :=
    ⟨uniqAdd h (ha x y), fun e => e ▸ ha x y⟩
  have mulGraph (x y z : D) : M.mul x y z ↔ mul x y = z :=
    ⟨uniqMul h (hm x y), fun e => e ▸ hm x y⟩
  let zero := s.emb 0
  let one := s.emb 1
  have hz : M.zero zero := (s.zero _).mpr rfl
  have ho : M.succ zero one := (s.succ 0 _).mpr rfl
  have succGraph (x y : D) : M.succ x y ↔ add x one = y :=
    Iff.trans (openLaw h (imp (Z 0) (imp (S 0 1) (iff (S 2 3) (A 2 1 3))))
      (by decide) (row zero one x y x x x) hz ho) (addGraph x one y)
  refine {
    toStandard := s
    addFn := add
    mulFn := mul
    add_iff := addGraph
    mul_iff := mulGraph
    succ_iff := succGraph
    add_zero := ?_
    mul_one := ?_
    mul_zero := ?_
    add_comm := ?_
    mul_comm := ?_
    add_assoc := ?_
    mul_assoc := ?_
    mul_add := ?_
    le_iff := ?_
    least := ?_
    refl := ?_
    antisymm := ?_
    add_le := ?_
    mul_le := ?_
    discrete := ?_
  }
  · intro x
    exact (addGraph x zero x).mp
      (openLaw h (imp (Z 0) (A 1 0 1)) (by decide) (row zero x x x x x x) hz)
  · intro x
    exact (mulGraph x one x).mp
      (openLaw h (imp (Z 0) (imp (S 0 1) (B 2 1 2)))
        (by decide) (row zero one x x x x x) hz ho)
  · intro x
    exact (mulGraph x zero zero).mp
      (openLaw h (imp (Z 0) (B 1 0 0)) (by decide) (row zero x x x x x x) hz)
  · intro x y
    exact (addGraph x y (add y x)).mp
      (openLaw h (imp (A 0 1 2) (A 1 0 2)) (by decide) (row y x (add y x) x x x x)
        (ha y x))
  · intro x y
    exact (mulGraph x y (mul y x)).mp
      (openLaw h (imp (B 0 1 2) (B 1 0 2)) (by decide) (row y x (mul y x) x x x x)
        (hm y x))
  · intro x y z
    exact Eq.symm ((addGraph x (add y z) (add (add x y) z)).mp
      (openLaw h (imp (A 0 1 3) (imp (A 3 2 4) (imp (A 1 2 5) (A 0 5 4))))
        (by decide) (row x y z (add x y) (add (add x y) z) (add y z) x)
        (ha x y) (ha (add x y) z) (ha y z)))
  · intro x y z
    exact Eq.symm ((mulGraph x (mul y z) (mul (mul x y) z)).mp
      (openLaw h (imp (B 0 1 3) (imp (B 3 2 4) (imp (B 1 2 5) (B 0 5 4))))
        (by decide) (row x y z (mul x y) (mul (mul x y) z) (mul y z) x)
        (hm x y) (hm (mul x y) z) (hm y z)))
  · intro x y z
    exact (mulGraph x (add y z) (add (mul x y) (mul x z))).mp
      (openLaw h (imp (A 1 2 3) (imp (B 0 1 4) (imp (B 0 2 5)
        (imp (A 4 5 6) (B 0 3 6))))) (by decide)
        (row x y z (add y z) (mul x y) (mul x z) (add (mul x y) (mul x z)))
        (ha y z) (hm x y) (hm x z) (ha (mul x y) (mul x z)))
  · intro x y
    have hl := openLaw h (iff (L 0 1) (ex 2 (A 0 2 1))) (by decide) (row x y x x x x x)
    simpa [L, A, Str.sat, Str.sat_ex, Str.atomic, set, row, addGraph] using hl
  · intro x
    exact openLaw h (imp (Z 0) (L 0 1)) (by decide) (row zero x x x x x x) hz
  · intro x
    exact openLaw h (L 0 0) (by decide) (fun _ => x)
  · intro x y
    exact openLaw h (imp (L 0 1) (imp (L 1 0) (E 0 1))) (by decide) (row x y x x x x x)
  · intro x y z
    exact Iff.symm (openLaw h (imp (A 0 2 3) (imp (A 1 2 4) (iff (L 0 1) (L 3 4))))
      (by decide) (row x y z (add x z) (add y z) x x) (ha x z) (ha y z))
  · intro x y z hn
    have nz : ¬ M.zero z := fun p => hn ((s.zero z).mp p)
    constructor
    · exact openLaw h
        (imp (neg (Z 2)) (imp (B 0 2 3) (imp (B 1 2 4) (imp (L 3 4) (L 0 1)))))
        (by decide) (row x y z (mul x z) (mul y z) x x) nz (hm x z) (hm y z)
    · exact openLaw h (imp (B 0 2 3) (imp (B 1 2 4) (imp (L 0 1) (L 3 4))))
        (by decide) (row x y z (mul x z) (mul y z) x x) (hm x z) (hm y z)
  · intro x y
    exact openLaw h (imp (S 0 1) (imp (neg (L 2 0)) (L 1 2)))
      (by decide) (row y (add y one) x x x x x) ((succGraph _ _).mpr rfl)

end SIT.Semantics
