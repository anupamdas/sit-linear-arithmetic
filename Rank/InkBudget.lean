import Rank.Cascade

/-!
# The cost of instantiating a fixed rule over arbitrary internal formulas
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m} {P Q : Type} {f : P → T m} {A B : Form P}


open SIT.Sharp.Recast
abbrev ink (f : P → T m) (A : Form P) : T m := Sharp.Syntax.printed (m := W0 m) f A

theorem ink_std (f : P → T m) (a : Fm) : ink f a.embed = Warp.std m a :=
  FragModal.Model.print_embed (m := (W0 m).target) Sharp.hasWords _ _

theorem ink_eq (f : P → T m) (A : Form P) : ink f A =
    match A with
    | .hole i _ => f i
    | .atom a => (W0 m).R.word (atomWord a)
    | .imp a b => im (ink f a) (ink f b)
    | .iff a b => bi (ink f a) (ink f b)
    | .neg a => ng (ink f a)
    | .all x a => al (letter m x) (ink f a)
    | .bd x y a => Warp.bd (letter m x) (letter m y) (ink f a) := by
  cases A <;> rfl

theorem tiny_literal (h : Large s) (ts : List Tok) : Tiny s (size ((W0 m).R.word ts)) := by
  rw [sw]; exact tiny_nat h _

theorem tiny_join (p : Tiny s (size w)) (u : Tiny s (size q)) :
    Tiny s (size (w ⋄ q)) := by rw [cat]; exact p.add u

theorem tiny_ink (h : Large s) (g : ∀ i, Tiny s (size (f i))) (A : Form P) :
    Tiny s (size (ink f A)) := by
  induction A with
  | hole i => exact g i
  | atom a => exact tiny_literal h _
  | imp _ _ l r | iff _ _ l r =>
    rw [ink_eq]; exact tiny_join (tiny_literal h _) (tiny_join l r)
  | neg _ a =>
    rw [ink_eq]; exact tiny_join (tiny_literal h _) a
  | all _ _ a =>
    rw [ink_eq]; exact tiny_join (tiny_literal h _) (tiny_join (tiny_literal h _) a)
  | bd _ _ _ a =>
    rw [ink_eq]; exact tiny_join (tiny_literal h _)
      (tiny_join (tiny_literal h _) (tiny_join (tiny_literal h _) a))

theorem tiny_block (h : Large s) (g : ∀ i, Tiny s (size (f i))) (d : List (Form P)) :
    Tiny s (size (Sharp.Syntax.block (m := W0 m) f d)) := by
  induction d with
  | nil =>
    change Tiny s (size (Warp.nil m))
    rw [se]; exact tiny_zero _
  | cons A d ih =>
    change Tiny s (size (line (ink f A) ⋄ Sharp.Syntax.block (m := W0 m) f d))
    exact tiny_join (tiny_join (tiny_ink h g _) (tiny_literal h _)) ih

def Proof (s : m.X) (f : P → T m) (A : Form P) := Brief s (ink f A)

structure Batch (s : m.X) (f : P → T m) : Prop where
  large : Large s
  fits : ∀ i, Tiny s (size (f i))
  valid : ∀ i, Formed (f i)

theorem Batch.form (h : Batch s f) (A : Form P) : Formed (ink f A) :=
  (Sharp.Syntax.closed (W0 m)).print_form h.valid A

theorem Batch.literal (h : Batch s f) (p : UniformProof A) : Proof s f A := by
  obtain ⟨ds,d⟩ := fixedList p
  exact ⟨_,tiny_block h.large h.fits ds,d (W0 m) f h.valid (fun i => (h.valid i).1.1.1)⟩


end
end Rank.Gap

