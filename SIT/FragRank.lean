import SIT.FragScale

/-!
The original graph language is a sublanguage of the smash-free Buss
language. Its bounded quantifier ranges over an arbitrary variable, so it
counts as ordinary, never sharp. We keep both polarities to handle
negation, implication and the primitive biconditional. The positive rank
is the least Sigma level and the negative rank is the least Pi level
for this structural classification. A malformed bound is rejected.
-/
namespace SIT.FragRank

structure Ranks where
  pos : Nat
  neg : Nat
  deriving DecidableEq, Repr

namespace Ranks
def atom : Ranks := ⟨0,0⟩
def flip (r : Ranks) : Ranks := ⟨r.neg,r.pos⟩
def join (r s : Ranks) : Ranks := ⟨max r.pos s.pos, max r.neg s.neg⟩
def arrow (r s : Ranks) := r.flip.join s
def equiv (r s : Ranks) := (r.arrow s).join (s.arrow r)
def univ (r : Ranks) : Ranks := ⟨max 1 r.neg + 1, max 1 r.neg⟩
def someQ (r : Ranks) : Ranks := r.flip.univ.flip
end Ranks

def ranks : Fm → Ranks
  | .atom _ => .atom
  | .hole i _ => nomatch i
  | .neg a => (ranks a).flip
  | .imp a b => (ranks a).arrow (ranks b)
  | .iff a b => (ranks a).equiv (ranks b)
  | .all _ a => (ranks a).univ
  | .bd _ _ a => (ranks a).univ

def test (i : Nat) (a : Fm) : Bool := a.bounded && decide ((ranks a).pos ≤ i)
def dual (i : Nat) (a : Fm) : Bool := a.bounded && decide ((ranks a).neg ≤ i)

theorem test_iff {i : Nat} {a : Fm} :
    test i a = true ↔ a.bounded = true ∧ (ranks a).pos ≤ i := by simp [test]

theorem dual_iff {i : Nat} {a : Fm} :
    dual i a = true ↔ a.bounded = true ∧ (ranks a).neg ≤ i := by simp [dual]

theorem bounded {i : Nat} {a : Fm} (ha : test i a = true) : a.bounded = true :=
  (test_iff.mp ha).1

theorem mono {i j : Nat} {a : Fm} (h : i ≤ j) (ha : test i a = true) : test j a = true :=
  test_iff.mpr ⟨bounded ha,Nat.le_trans (test_iff.mp ha).2 h⟩

theorem ranks_le (a : Fm) : (ranks a).pos ≤ a.len ∧ (ranks a).neg ≤ a.len := by
  induction a with
  | atom a => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | hole i _ => cases i
  | _ =>
    simp only [ranks, Form.len, varLen, Ranks.equiv, Ranks.arrow, Ranks.join, Ranks.flip,
      Ranks.univ]
    omega

theorem of_len {i : Nat} {a : Fm} (h : a.bounded = true) (hi : a.len ≤ i) :
    test i a = true := test_iff.mpr ⟨h,Nat.le_trans (ranks_le a).1 hi⟩

theorem eventually {a : Fm} (h : a.bounded = true) : ∃ i, test i a = true :=
  ⟨_,of_len h (Nat.le_refl _)⟩

theorem open_zero (a : Fm) (ha : FragScale.openMatrix a = true) :
    a.bounded = true ∧ ranks a = Ranks.atom := by
  induction a with
  | atom _ => exact ⟨rfl,rfl⟩
  | hole i _ => cases i
  | all | bd => contradiction
  | neg a ih =>
    obtain ⟨b,r⟩ := ih ha
    rw [Form.bounded,ranks,r]
    exact ⟨b,rfl⟩
  | imp a b ia ib | iff a b ia ib =>
    simp only [FragScale.openMatrix, Bool.and_eq_true] at ha
    obtain ⟨ba,ra⟩ := ia ha.1
    obtain ⟨bb,rb⟩ := ib ha.2
    rw [Form.bounded,ba,bb,ranks,ra,rb]
    exact ⟨rfl,rfl⟩

theorem prefix_one (a : Fm) (ha : FragScale.existentialPrefix a = true) :
    test 1 a = true := by
  induction a using FragScale.existentialPrefix.induct with
  | case1 x y a ih =>
    rw [FragScale.existentialPrefix, Bool.and_eq_true] at ha
    obtain ⟨b,le⟩ := test_iff.mp (ih ha.2)
    apply test_iff.mpr
    simp only [Form.bounded,ha.1,b,ranks,Ranks.flip,Ranks.univ]
    exact ⟨rfl, Nat.max_le.mpr ⟨(Nat.le_refl _), le⟩⟩
  | case2 a h =>
    rw [FragScale.existentialPrefix] at ha <;> try exact h
    obtain ⟨b,r⟩ := open_zero _ ha
    exact test_iff.mpr ⟨b, by rw [r]; exact Nat.zero_le _⟩

theorem of_prefix {i : Nat} (hi : 1 ≤ i) (a : Fm)
    (ha : FragScale.existentialPrefix a = true) : test i a = true :=
  mono hi (prefix_one _ ha)
end SIT.FragRank
