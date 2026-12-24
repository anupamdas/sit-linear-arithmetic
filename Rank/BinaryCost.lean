import Rank.BinaryList

/-!
# A uniform short proof by iteration on the bits of the input
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m}


theorem numerals {A : Type} [Variables m A] [Boxed m A] {f : A → m.X} (a : m.Dfn f) :
    WD (fun x => number (f x)) := by
  have u := (Dfn.const (width:m.X)).mul (a.len.add (Dfn.const 1))
  apply WD.of_graph u (fun _ => number_size _)
  have d := (Dfn.const 4 |>.mul u).add (Dfn.const 1)
  have f' := a.add (Dfn.const 1)
  have v : m.E (fun x : A × m.X => ∃ z, z < twoPow ((f x.1+1)*spanWidth (f x.1)) ∧
      Filled z (spanWidth (f x.1)) (f x.1+1) ∧
      fetch z (spanWidth (f x.1)) (f x.1) = text x.2) := by
    apply (f'.lift.mul d.lift).twoPow.ex_lt
    exact (filled_elem (Part.id _).snd.term d.lift.lift f'.lift.lift).and
      ((fetch_elem (Part.id _).snd.term d.lift.lift a.lift.lift).eq
        (WD.text (Part.id _).fst.snd.term))
  refine v.congr fun x => ?_
  constructor
  · rintro ⟨z,_,g,e⟩; exact (g.output (lt_add_one _)).trans e
  intro e
  exact ⟨_,(full (f x.1)).choose_spec.1,(full _).choose_spec.2,e⟩

theorem number_tiny (h : Large s) (t : Fits s x) : Tiny s (size (number x)) :=
  ((tiny_nat h width).mul (Tiny.add t (tiny_one h))).mono (number_size _)

def high (x i : m.X) := m.R.msp x (cutSub (m.R.len x) i)

omit [Engine.Wide m] in
theorem high_zero (x : m.X) : high x 0 = 0 := by
  have e := cutSub_of_le (nn (m.R.len x))
  rw [zero_add] at e
  rw [high,e,cut le_rfl]

omit [Engine.Wide m] in
theorem high_last (x : m.X) : high x (m.R.len x) = x := by
  have e := cutSub_of_le (le_refl (m.R.len x))
  rw [high,show cutSub (m.R.len x) (m.R.len x) = 0 by counting,msp0]

omit [Engine.Wide m] in
theorem high_le (x i : m.X) : high x i ≤ x :=
  Blocks.Weak.msp_le m.basic _ _

omit [Engine.Wide m] in
theorem high_next (e : i < m.R.len x) :
    high x i = m.R.half (high x (i+1)) ∧ high x (i+1) ≠ 0 := by
  have a := cutSub_of_le e.le
  have b := cutSub_of_le (step e)
  have g : cutSub (m.R.len x) i = cutSub (m.R.len x) (i+1)+1 := by counting
  refine ⟨by rw [high,high,g,msps],?_⟩
  have u := lcut x (cutSub (m.R.len x) (i+1)) (by counting [nn i])
  intro y
  rw [show m.R.msp x (cutSub (m.R.len x) (i+1)) = _ from y,lzero] at u
  counting [nn i]

theorem Brief.binary {f : m.X → T m} (h : Large s) (t : Fits s n)
    (e : WD f) (form : ∀ i, i ≤ n → Formed (f i))
    (ini : Brief s (f 0)) (more : ∀ i, i ≤ n → i ≠ 0 →
      Brief s (im (f (m.R.half i)) (f i))) : Brief s (f n) := by
  have j : m.Dfn (high n) := (Dfn.const _).msp ((Dfn.const _).cutSub (Part.id m).term)
  rw [← high_last n]
  refine series (f := fun i => f (high n i)) h t (compose e.code j)
    (fun _ _ => form _ (high_le ..)) (by dsimp only; rw [high_zero]; exact ini) ?_
  intro i l
  obtain ⟨r,b⟩ := high_next l
  dsimp only; rw [r]
  exact more _ (high_le ..) b


end
end Rank.Gap

