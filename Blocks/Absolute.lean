import Blocks.Domain

/-!
# Sharp and bounded absoluteness

Two different hypotheses are needed. A noninitial substructure can
inherit sharp formulas from the ambient model if it contains all the
length intervals. A cut inherits all bounded formulas.
-/
namespace Blocks
open SIT SIT.Semantics SIT.FragBuss SIT.FragRank

def Restricted (p : Term → Prop) : Formula → Prop
  | .eq .. | .le .. => True
  | .neg a => Restricted p a
  | .imp a b | .iff a b => Restricted p a ∧ Restricted p b
  | .all .. | .ex .. => False
  | .bex i t a | .ball i t a => t.omits i = true ∧ p t ∧ Restricted p a

abbrev OnlyLengths (a : Formula) := Restricted (fun t => t.sharp = true) a

variable {a : Formula}

theorem only_lengths (hb : a.bounded = true) (h : a.rank.pos = 0 ∨ a.rank.neg = 0) :
    OnlyLengths a := by
  unfold OnlyLengths
  induction a with
  | eq | le => trivial
  | all | ex => contradiction
  | neg a ih => exact ih hb h.symm
  | imp a b ia ib | iff a b ia ib =>
    simp only [Formula.bounded,Bool.and_eq_true] at hb
    simp only [Formula.rank,Ranks.equiv,Ranks.arrow,Ranks.join,Ranks.flip] at h
    exact ⟨ia hb.1 (by omega),ib hb.2 (by omega)⟩
  | ball i t a ih | bex i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at hb
    simp only [Formula.rank] at h
    cases e : t.sharp with
    | true =>
      simp only [e,if_true] at h
      exact ⟨hb.1,e,ih hb.2 h⟩
    | false =>
      simp only [e,Bool.false_eq_true,if_false,Ranks.univ,Ranks.someQ,Ranks.flip] at h
      omega

theorem test_length (h : a.test 0 = true) : OnlyLengths a := by
  have ⟨b,h⟩ := Formula.test_iff.mp h
  exact only_lengths b (Or.inl (by omega))

theorem restrict_bounded (h : a.bounded = true) : Restricted (fun _ => True) a := by
  induction a with
  | eq | le => trivial
  | neg a ih => exact ih h
  | all | ex => contradiction
  | imp a b ia ib | iff a b ia ib =>
    simp only [Formula.bounded,Bool.and_eq_true] at h
    exact ⟨ia h.1,ib h.2⟩
  | ball i t a ih | bex i t a ih =>
    simp only [Formula.bounded,Bool.and_eq_true] at h
    exact ⟨h.1,trivial,ih h.2⟩

namespace Domain
variable {D : Type} {R : Ops D} {p : Term → Prop} (U : Domain R)

theorem absolute (ha : Restricted p a)
    (hp : ∀ t, p t → ∀ σ y, R.le y (R.eval (U.lift σ) t) → U.mem y)
    (σ : Val U.El) :
    U.ops.sat σ a ↔ R.sat (U.lift σ) a := by
  induction a generalizing σ with
  | eq t v => rw [Ops.sat,Ops.sat,Subtype.ext_iff,U.eval,U.eval]
  | le t v =>
    rw [Ops.sat,Ops.sat,← U.eval,← U.eval]
    rfl
  | all | ex => contradiction
  | neg a ih => rw [Ops.sat,Ops.sat,ih ha]
  | imp a b ia ib | iff a b ia ib => rw [Ops.sat,Ops.sat,ia ha.1,ib ha.2]
  | ball i t a ih =>
    obtain ⟨fresh,pt,ra⟩ := ha
    simp only [Ops.sat,U.ops.eval_set _ i _ _ fresh,R.eval_set _ i _ _ fresh,
      ih ra,U.lift_set]
    constructor
    · intro f y sy
      have sm := hp _ pt σ _ sy
      exact f ⟨y,sm⟩ (by rwa [← U.eval] at sy)
    · exact fun f y sy => f y.val (by rw [← U.eval]; exact sy)
  | bex i t a ih =>
    obtain ⟨fresh,pt,ra⟩ := ha
    simp only [Ops.sat,U.ops.eval_set _ i _ _ fresh,R.eval_set _ i _ _ fresh,
      ih ra,U.lift_set]
    constructor
    · rintro ⟨y,sy,cy⟩
      exact ⟨y.val,by rw [← U.eval]; exact sy,cy⟩
    · rintro ⟨y,sy,cy⟩
      have sm := hp _ pt σ _ sy
      exact ⟨⟨y,sm⟩,by rwa [← U.eval] at sy,cy⟩

theorem bounded (h : U.Initial) (ha : a.bounded = true) (σ : Val U.El) :
    U.ops.sat σ a ↔ R.sat (U.lift σ) a :=
  U.absolute (restrict_bounded ha) (fun t _ τ _ hy =>
    h (by rw [← U.eval]; exact (U.ops.eval τ t).2) hy) σ

theorem sharp (h : U.Lengths) (ha : a.test 0 = true) (σ : Val U.El) :
    U.ops.sat σ a ↔ R.sat (U.lift σ) a := by
  apply U.absolute (test_length ha)
  intro t ht τ y hy
  cases t with
  | len t =>
    rw [Ops.eval,← U.eval] at hy
    exact h (U.ops.eval τ t).2 hy
  | _ => contradiction

end Domain
end Blocks

