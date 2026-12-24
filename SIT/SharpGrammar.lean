import SIT.FragCalcGuards
import SIT.FragLengthGraph
import SIT.FragPresentationDef

/-!
# The level-zero grammar on ordinary Hilbert words

At rank zero the two polarities coincide. The guard of a recognised
computation or sharp binder has a fixed literal shape. The matrix test
descends only into the consequent of the connecting implication. The
admission equations are independent of any positivity hypothesis.
-/

namespace SIT.Sharp
open Form FragPresentation FragRank

/-- The structural part of the test, before imposing absence of name one. -/
def levelZero (L : Fm) : Fm → Bool
  | .atom _ => true
  | .hole e _ => nomatch e
  | .neg a => levelZero L a
  | .imp a b | .iff a b => levelZero L a && levelZero L b
  | .bd .. => false
  | .all x (.imp g a) => (Instr.read L x g).isSome && levelZero L a
  | .all .. => false

/-- All the induction-matrix conditions in one test. Checking the guard
literal itself discharges well-formedness and name restrictions on the
parts skipped by this recursion for every clean length formula. -/
def matrix (L : Fm) : Fm → Bool
  | .atom a => decide (1 ∉ a.vars)
  | .hole e _ => nomatch e
  | .neg a => matrix L a
  | .imp a b | .iff a b => matrix L a && matrix L b
  | .bd .. => false
  | .all x (.imp g a) => (Instr.read L x g).isSome && matrix L a
  | .all .. => false

def pass (positive : Bool) (o : Option Ranks) : Prop :=
  ∃ r, o = some r ∧ (if positive then r.pos else r.neg) ≤ 0

private theorem arrow_pass (s : Bool) (o p : Option Ranks) :
    pass s (rank.returnArrow o p) ↔ pass (!s) o ∧ pass s p := by
  cases o <;> cases p <;> cases s <;>
    simp [pass,rank.returnArrow,Ranks.arrow,Ranks.flip,Ranks.join,Nat.max_le] <;> omega

private theorem equiv_pass (s : Bool) (o p : Option Ranks) :
    pass s (rank.returnIff o p) ↔ pass false o ∧ pass true p ∧ pass false p ∧ pass true o := by
  cases o <;> cases p <;> cases s <;>
    simp [pass,rank.returnIff,Ranks.equiv,Ranks.arrow,Ranks.flip,Ranks.join,Nat.max_le] <;> omega

/-- Equivalence at *both* polarities removes a special case under negation. -/
theorem levelZero_iff (L a : Fm) (s : Bool) :
    levelZero L a = true ↔ pass s (rank L a) := by
  induction a using rank.induct L generalizing s with
  | case1 a => cases s <;> simp [levelZero,pass,rank,Ranks.atom]
  | case2 a ih =>
    rw [levelZero,rank,ih (!s)]
    cases rank L a <;> cases s <;> simp [pass,Ranks.flip]
  | case3 a b ih jh =>
    rw [levelZero,Bool.and_eq_true,rank,arrow_pass,ih (!s),jh s]
  | case4 a b ih jh =>
    rw [levelZero,Bool.and_eq_true,rank,equiv_pass,← ih,← ih,← jh,← jh]
    simp [and_assoc,and_comm,and_left_comm]
  | case5 y a => simp [levelZero,rank,pass]
  | case6 x y a ne _ =>
    rw [levelZero,rank,if_neg ne]
    cases rank L a <;> cases s <;> simp [pass,Ranks.univ] <;> omega
  | case7 x g a ok ih => simp [levelZero,rank,ok,ih s]
  | case8 x g a bad => simp [levelZero,rank,bad,pass]
  | case9 x a h =>
    cases a with
    | imp g a => exact (h g a rfl).elim
    | _ => simp [levelZero,rank,pass]

theorem levelZero_admits (L : Fm) : levelZero L = admits L 0 := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [levelZero_iff L a true,admits_iff]
  rfl

variable {L a b g : Fm} {x : Nat}

theorem read_valid (hL : Clean L) (hr : (Instr.read L x g).isSome = true) :
    x ≠ 1 ∧ g.WF ∧ 1 ∉ g.vars := by
  obtain ⟨o,ho⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨hv,rfl⟩ := Instr.read_iff.mp ho
  exact ⟨by have ha := hv.1; unfold active at ha; omega, Instr.wf hL.wf _ _, Instr.avoids hL.avoids hv⟩

theorem matrix_levelZero (hL : Clean L) (a : Fm) :
    matrix L a = true ↔ levelZero L a = true ∧ a.WF ∧ 1 ∉ a.vars := by
  induction a using rank.induct L with
  | case1 a => simp [matrix,levelZero,WF,vars]
  | case2 a ih => exact ih
  | case3 a b ih jh | case4 a b ih jh =>
    simp [matrix,levelZero,WF,vars,ih,jh,and_assoc,and_comm,and_left_comm]
  | case5 y a | case6 _ y a _ _ => simp [matrix,levelZero]
  | case7 x g a ok ih =>
    obtain ⟨hx,hw,hf⟩ := read_valid hL ok
    simp [matrix,levelZero,ok,WF,vars,hw,hf,Ne.symm hx,ih]
  | case8 x g a bad => simp [matrix,levelZero,bad]
  | case9 x a h =>
    cases a with
    | imp g a => exact (h g a rfl).elim
    | _ => simp [matrix,levelZero]

theorem matrix_iff (hL : Clean L) (a : Fm) :
    matrix L a = true ↔ admits L 0 a = true ∧ a.WF ∧ 1 ∉ a.vars := by
  rw [matrix_levelZero hL,levelZero_admits]

theorem matrix_bind (h : Instr.Valid x o) (L a : Fm) :
    matrix L (FragPresentation.bind L x o a) = matrix L a := by
  simp [FragPresentation.bind,matrix,Instr.read_iff.mpr ⟨h,(rfl : o.guard L x = _)⟩]

theorem matrix_prune (hL : Clean L) (m : List Fm) (h : matrix L a = true) :
    matrix L (Marking.prune (Guards.guarded L m) a) = true := by
  obtain ⟨ha,hw,hf⟩ := (matrix_iff hL _).mp h
  exact (matrix_iff hL _).mpr ⟨Guards.prune_admits L _ _ _ ha,
    FragCalc.Pruning.prune_wf _ hw,Marking.prune_absent _ (by decide) hf⟩
end SIT.Sharp
