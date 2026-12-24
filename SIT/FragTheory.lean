import SIT.FragCalc
import SIT.FragWordBase

/-!
# A fragment and its models

The finite axioms include the original relational arithmetic base. No
induction hypothesis is assumed besides validity of exactly those induction
instances admitted by the fragment. Basic word arithmetic needs only that
the induction test include bounded existential prefixes.
-/
namespace SIT.FragModal
open Semantics

structure Theory where
  allowed : Fm → Bool
  axioms : List Fm
  wf : ∀ a ∈ axioms, a.WF
  base : ∀ a ∈ Arithmetic.base, a ∈ axioms

namespace Theory
abbrev Proves (T : Theory) := @FragCalc.Provable Empty T.allowed T.axioms
def Positive (T : Theory) : Prop :=
  ∀ a : Fm, FragScale.existentialPrefix a = true → T.allowed a = true
end Theory

structure Model (T : Theory) where
  D : Type
  M : Str D
  R : RingOps M
  hb : M.Models T.axioms
  hi : FragCalc.Induction T.allowed M

namespace Model
variable {T : Theory}

theorem weak (m : Model T) (h : T.Positive) : FragWord.Weak m.M :=
  fun a ha hf => m.hi a (h a ha) (Form.bounded_wf (FragWord.prefix_bounded a ha)) hf

noncomputable def ofModels {X : Type} [Nonempty X] (M : Str X)
    (hb : M.Models T.axioms) (hi : FragCalc.Induction T.allowed M) : Model T :=
  ⟨X,M,ringOps (fun a ha => hb a (T.base a ha)),hb,hi⟩

instance (m : Model T) : Nonempty m.D := ⟨m.R.emb 0⟩
end Model
end SIT.FragModal
