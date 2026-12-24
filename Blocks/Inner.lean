import Blocks.Intervals
import Blocks.Compact

/-!
# The interpreted arithmetic in S

A multiplicative cut contained in the logarithm of the ambient PIND
model satisfies all bounded induction. The first stabilized logarithm
already suffices. All induction formulas remain in the original language.
-/
namespace Blocks
open SIT SIT.Semantics SIT.FragBuss Blocks.Weak Blocks.Local

namespace Domain
variable {D : Type} {R : Ops D} (U : Domain R) (b : R.Basic) (h : PInduction R)

def BelowLengths : Prop := ∀ x : U.El, ∃ y, R.le x.val (R.len y)

def asCut (g : U.Initial) : Cut R := ⟨U.mem,U.one,g,U.add⟩

theorem asCut_mul (g : U.Initial) : (U.asCut g).Mult :=
  fun hx hy => U.mul hx hy

include b h

theorem bounded_ind (g : U.Initial) (s : U.BelowLengths) :
    ∀ (a : Formula), a.bounded = true → ∀ i (σ : Val U.El),
      U.ops.sat (set σ i U.ops.zero) a →
      (∀ x, U.ops.sat (set σ i x) a → U.ops.sat (set σ i (U.ops.succ x)) a) →
      ∀ d, U.ops.sat (set σ i d) a := by
  intro a ha i σ z step d
  let I := U.asCut g
  have hi : ∀ j, I.mem (U.lift σ j) := fun j => (σ j).2
  have full (x : U.El) :
      U.ops.sat (set σ i x) a ↔ R.sat (set (U.lift σ) i x.val) a := by
    rw [U.bounded g ha,U.lift_set]
  obtain ⟨x,dx⟩ := s d
  obtain ⟨u,hu,hc⟩ := Cut.estimate b h (U.asCut_mul g) ha (Cut.mem_set hi i d.2)
  obtain ⟨w,hw⟩ := s ⟨u,hu⟩
  apply (full d).mpr
  apply induction_below b h ha _ _ dx (w := w) _ ((full _).mp z)
  · intro y ys truth
    let t : U.El := ⟨y,g d.2 (b.discrete.trans (le_add b _ R.one) ys)⟩
    exact (full (U.ops.succ t)).mp (step t ((full t).mpr truth))
  · intro y le
    have self : Cut.Below R (U.lift σ) (U.lift σ) := fun _ => b.discrete.refl _
    exact (hc _ (self.set i le)).up b hw

theorem all_models (g : U.Initial) (s : U.BelowLengths) (i : Nat) :
    U.ops.Models i :=
  ⟨U.basic b,fun a ha => U.bounded_ind b h g s a (Formula.test_iff.mp ha).1⟩

end Domain

namespace Cut
variable {D : Type} {R : Ops D} (b : R.Basic) (h : PInduction R)

def inner := (J b h).domain b h (J_mult b h)

theorem initial_inner : (inner b h).Initial :=
  (J b h).domain_initial b h (J_mult b h)

theorem has_lengths : (inner b h).BelowLengths :=
  fun z => ((J_formula b h z.val).mp z.2).1

theorem inner_models (i : Nat) : (inner b h).ops.Models i :=
  (inner b h).all_models b h (initial_inner b h) (has_lengths b h) i

theorem inner_length :
    FragPresentation.Means (inner b h).ops FragLengthGraph.lengthF :=
  Sharp.means_length (inner_models b h 0)

theorem valid_T (i : Nat) {A : Fm} (hp : Proves (T i) A) :
    (inner b h).ops.graphs.Valid A :=
  FragCalc.sound
    (FragPresentation.models_extension _ (inner_models b h i).toBasic (inner_length b h))
    (FragPresentation.sound (inner_models b h i) (inner_length b h)) hp

theorem valid_S {A : Fm} (hp : Proves S A) :
    (inner b h).ops.graphs.Valid A :=
  sound (T_models_S (inner_models b h 0)) hp

theorem absolute {a : Formula} (ha : a.bounded = true) (σ : Val (inner b h).El) :
    (inner b h).ops.sat σ a ↔ R.sat ((inner b h).lift σ) a :=
  (inner b h).bounded (initial_inner b h) ha σ

end Cut
end Blocks

