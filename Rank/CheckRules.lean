import Rank.CheckApply

/-!
# Proof search for the numerical certification rules
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ} {U : ∀ m : Engine, Γ.Args m → m.X → Prop}


macro "gap_slots" : tactic => `(tactic|
  (repeat' first | apply here | apply Slots.left | apply Slots.right))

macro "gap_value" : tactic => `(tactic|
  (first
    | assumption
    | solve | (apply Value.ofRange; first | exact Range.zero _ | exact Range.one _ | apply Range.number | exact numeral _ _)
    | exact Range.zero _
    | exact Range.one _
    | apply Range.number
    | exact numeral _ _
    | apply Range.mul
    | apply Range.add
    | apply Range.half
    | apply Range.sub
    | apply Range.msp
    | apply Value.len
    | apply Value.half
    | apply Value.add
    | apply Value.mul
    | apply Value.msp
    | apply Value.sub
    | solve | (apply Value.atSlots tape; gap_slots)
    | solve | (apply Range.atSlots index; gap_slots)
    | apply Value.ofRange))

macro "gap_step" : tactic => `(tactic|
  (first
    | assumption
    | apply Positive.and
    | apply Positive.or
    | apply Positive.when
    | apply Range.storage
    | apply Range.ex
    | apply Range.all
    | apply Signed.pro
    | exact Signed.const _ _
    | apply Signed.and
    | apply Signed.or
    | apply Signed.neg
    | apply Signed.imp
    | apply Range.allSigned
    | apply Range.existsSigned
    | apply Value.eq
    | apply Value.ne
    | apply Value.lt
    | apply Value.le
    | gap_value))

macro "gap_check" : tactic => `(tactic| (repeat' gap_step))


end
end Rank.Gap.Check

