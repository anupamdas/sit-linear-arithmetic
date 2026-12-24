import Rank.Bounded

/-!
# Powers of two at all indices, including nonstandard indices
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {f g : A → m.X} {P Q : A → Prop} {k n l x y z i j : m.X}


variable [Wide m]

def last2 (x : m.X) := (edge_exists (short x)).choose
def twoPow (x : m.X) := last2 x+1
theorem last2_is (x : m.X) : m.lang.boundary x (last2 x) := (edge_exists (short x)).choose_spec
theorem last2_spec (x y : m.X) : last2 x=y ↔ m.lang.boundary x y :=
  ⟨fun e => (edge x y).mpr (by rw [← e]; exact (edge ..).mp (last2_is x)),fun h => edge_unique (last2_is _) h⟩
theorem last2_mono (h : x ≤ y) : last2 x ≤ last2 y :=
  edge_le (last2_is y) (((edge ..).mp (last2_is x)).1.le.trans h)

theorem Dfn.last2 (h : m.Dfn f) : m.Dfn (fun a => Engine.last2 (f a)) := by
  apply Dfn.of_graph
  · intro b; obtain ⟨v,e⟩ := h.estimate b
    exact ⟨_,fun a c => last2_mono (e a c)⟩
  change m.E (fun x : A × m.X => Engine.last2 (f x.1) = x.2)
  exact (E.congr (P := fun x : A × m.X => m.R.len x.2 = f x.1 ∧ m.R.len (x.2+1) = f x.1+1)
    (by elem_arith) (fun x => ((last2_spec _ _).trans (edge ..)).symm))

theorem Dfn.twoPow (h : m.Dfn f) : m.Dfn (fun a => Engine.twoPow (f a)) :=
  h.last2.add (Dfn.const _)

theorem twoPow_zero (m : Engine) [Wide m] : twoPow (0:m.X) = 1 := by
  rw [twoPow,(last2_spec ..).mpr (edge_zero m),zero_add]

theorem twoPow_succ (x : m.X) : twoPow (x+1) = 2*twoPow x := by
  unfold twoPow
  rw [(last2_spec ..).mpr (edge_double (last2_is x))]
  ring

theorem twoPow_one (m : Engine) [Wide m] : twoPow (1:m.X) = 2 := by
  simpa [twoPow_zero] using twoPow_succ (0 : m.X)

theorem twoPow_pos (x : m.X) : 0 < twoPow x := pos_iff.mpr le_add_self

theorem twoPow_len (x : m.X) : m.R.len (twoPow x) = x+1 := ((edge ..).mp (last2_is _)).2

theorem le_twoPow (x y : m.X) : m.R.len x ≤ y ↔ x < twoPow y := by
  rw [twoPow,next_iff]
  exact ⟨edge_le (last2_is _),fun h => (lmono h).trans ((edge ..).mp (last2_is _)).1.le⟩

theorem twoPow_lt (h : x < y) : twoPow x < twoPow y := by
  rw [← le_twoPow,twoPow_len]
  exact step h

theorem twoPow_mono (h : x ≤ y) : twoPow x ≤ twoPow y :=
  add_le_add_right (last2_mono h) _

theorem twoPow_add (x y : m.X) : twoPow (x+y) = twoPow x*twoPow y := by
  have f : m.E (fun y => twoPow (x+y) = twoPow x*twoPow y) :=
    ((Dfn.const x |>.add (Part.id m).term).twoPow).eq ((Dfn.const _).mul (Part.id m).term.twoPow)
  refine f.up (nn _) (by simp [twoPow_zero]) ?_
  intro j _ _ h
  rw [← add_assoc,twoPow_succ,twoPow_succ,h]
  ring


end
end Rank.Engine

