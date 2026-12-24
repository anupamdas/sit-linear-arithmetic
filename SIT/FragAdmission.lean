import SIT.FragGuards

/-!
# The induction grammar with functional guards

Only actual variable bounds count towards alternation. An unbounded
universal quantifier is rejected unless its guard has a recognized
deterministic or sharply bounded meaning. Recognition is on plain Fm.
-/

namespace SIT.FragPresentation
open FragBuss FragRank Semantics Form

def rank (L : Fm) : Fm → Option Ranks
  | .atom _ => some .atom
  | .hole e _ => nomatch e
  | .neg a => (rank L a).map Ranks.flip
  | .imp a b => returnArrow (rank L a) (rank L b)
  | .iff a b => returnIff (rank L a) (rank L b)
  | .bd x y a => if x = y then none else (rank L a).map Ranks.univ
  | .all x (.imp g a) => if (Instr.read L x g).isSome then rank L a else none
  | .all .. => none
where
  returnArrow (a b : Option Ranks) := do return (← a).arrow (← b)
  returnIff (a b : Option Ranks) := do return (← a).equiv (← b)

def admits (L : Fm) (i : Nat) (a : Fm) : Bool :=
  (rank L a).any (fun r => decide (r.pos ≤ i))

theorem admits_iff {L a : Fm} {i : Nat} :
    admits L i a = true ↔ ∃ r, rank L a = some r ∧ r.pos ≤ i := by
  unfold admits
  cases rank L a <;> simp

theorem rank_old (L : Fm) (a : Fm) (ha : a.bounded = true) :
    rank L a = some (ranks a) := by
  induction a with
  | atom => rfl
  | hole i => cases i
  | all => contradiction
  | bd x y a ih =>
    simp only [Form.bounded,Bool.and_eq_true,bne_iff_ne] at ha
    simp [rank,ranks,ha.1,ih ha.2]
  | neg a ih => simp [rank,ranks,ih ha]
  | imp a b ih jh | iff a b ih jh =>
    simp only [Form.bounded,Bool.and_eq_true] at ha
    simp [rank,rank.returnArrow,rank.returnIff,ranks,ih ha.1,jh ha.2]

theorem old_eq (L : Fm) (i : Nat) (a : Fm) (ha : a.bounded = true) :
    admits L i a = FragRank.test i a := by
  simp [admits,rank_old L a ha,FragRank.test,ha]

theorem positive (L : Fm) {i : Nat} (hi : 1 ≤ i) (a : Fm)
    (h : FragScale.existentialPrefix a = true) : admits L i a = true := by
  rw [old_eq L i a (FragWord.prefix_bounded a h)]
  exact of_prefix hi a h

structure Clean (L : Fm) : Prop where
  wf : L.WF
  avoids : 1 ∉ L.vars
  free : ∀ j, j ≠ 2 → j ≠ 3 → L.Fresh j

variable {D : Type} {R : Ops D} {L : Fm}

def Means (R : Ops D) (L : Fm) := ∀ σ, R.graphs.sat σ L ↔ R.len (σ 2) = σ 3

def bind (L : Fm) (x : Nat) (o : Instr) (a : Fm) := all x (imp (o.guard L x) a)

theorem rank_bind {x : Nat} {o : Instr} (h : o.Valid x) (L a : Fm) :
    rank L (bind L x o a) = rank L a := by
  simp [bind,rank,Instr.read_iff.mpr (And.intro h (rfl : o.guard L x = _))]

theorem sat_bind (hb : R.Basic) (hl : Means R L) {x : Nat} {o : Instr} (h : o.Valid x)
    (a : Fm) (σ : Val D) :
    R.graphs.sat σ (bind L x o a) ↔ if o.many then
      ∀ v, R.le v (R.eval σ (o.expr .var)) → R.graphs.sat (set σ x v) a
      else R.graphs.sat (set σ x (R.eval σ (o.expr .var))) a := by
  simp only [bind,Str.sat,Instr.guard_sat hb hl h]
  split <;> simp_all

end SIT.FragPresentation
