import Rank.Actions

/-!
# The graph of one translation step on a decoded record
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


def hasFrame (x : T m) := ∃ q : Frame m, q.Valid ∧ q.print=x ∧ True

namespace Plan
variable (p : Plan m)
open Classical in
def compute (f : T m → T m) (x : T m) :=
  if h : hasFrame x then p.act f h.choose else nil m

theorem computed {q : Frame m} (f : T m → T m) (h : q.Valid) :
    p.compute f q.print = p.act f q := by
  have e : hasFrame q.print := ⟨q,h,rfl,trivial⟩
  rw [compute,dif_pos e,Frame.unique e.choose_spec.1 h e.choose_spec.2.1]

theorem compute_graph (f : T m → T m) (x y : T m) :
    p.compute f x = y ↔ (¬hasFrame x ∧ nil m=y) ∨
    ∃ q : Frame m, q.Valid ∧ q.print=x ∧ p.act f q=y := by
  constructor
  · intro e
    by_cases h : hasFrame x
    · rw [compute,dif_pos h] at e
      exact .inr ⟨_,h.choose_spec.1,h.choose_spec.2.1,e⟩
    rw [compute,dif_neg h] at e
    exact .inl ⟨h,e⟩
  rintro (⟨a,t⟩|⟨q,h,rfl,t⟩)
  · rw [compute,dif_neg a,t]
  · rw [p.computed f h,t]

theorem compute_elem (r : m.Dfn i) (s : m.Dfn j) (g : WD u) (h : WD v) :
    m.E (fun x => p.compute (prior (i x) (j x)) (u x) = v x) := by
  simp only [p.compute_graph]
  apply E.or
  · exact (frame_some g (P := fun _ _ => True) (fun _ => (Scan.prop _).elem)).neg.and
      ((WD.fixed (nil m)).eq h)
  apply frame_some g
  intro d
  have a1 : WD (fun z : Layers A m => text z.1.1.2) := WD.text ((Part.id m).snd.term.lift.lift)
  have a2 : WD (fun z : Layers A m => text z.1.2) := WD.text ((Part.id m).snd.term.lift)
  have a3 : WD (fun z : Layers A m => text z.2) := WD.text ((Part.id m).snd.term)
  exact (p.act_elem d a1 a2 a3 r.lift.lift.lift s.lift.lift.lift).eq h.lift.lift.lift

end Plan

end
end Rank.Warp

