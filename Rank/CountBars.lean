import Rank.Tax

/-!
# Bounded definability of separator-weighted lengths
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


open Sharp Sharp.Uniform Sharp.Grammar

theorem bars_eq (h : WD u) (g : m.Dfn i) :
    m.E (fun x => bars (u x) = i x) := by
  have p : Uniform.Pred Uniform.twoInputs (fun d x =>
      ∃ a : d.R.Word, a.code = x.1 ∧ tallies.tally [.sep] d a = x.2) := by
    refine Uniform.firstInput.readWord (Γ := Uniform.twoInputs)
      (F := fun d x a => tallies.tally [.sep] d a = x.2) ?_
    intro Δ r e a t
    refine tallies.read [.sep] t (A := fun d y v => v = (r d y).2) ?_
    intro Γ s l v k
    exact k.eq ((Uniform.secondInput.lift e).lift l)
  obtain ⟨f,hf,s⟩ := p
  let σ := fun x => Blocks.pair (u x).code (i x)
  have t : ∀ j, m.Dfn (fun x => σ x j) := by
    intro j
    by_cases b : j=0 <;> simp only [σ,Blocks.pair,b,↓reduceIte]
    · exact h
    · exact g
  refine (sat_elem t hf).congr fun x => ?_
  rw [show m.R.sat (σ x) f ↔ _ from s (W0 m) (σ x) ((u x).code,i x) ⟨rfl,rfl⟩]
  constructor
  · rintro ⟨a,b,e⟩
    rw [← eqcode.mpr b]
    exact e
  exact fun y => ⟨_,rfl,y⟩

theorem WD.bars (h : WD u) : m.Dfn (fun x => Warp.bars (u x)) := by
  apply Dfn.of_graph
  · intro b; obtain ⟨v,e⟩ := h.size.estimate b
    exact ⟨v,fun x c => (bars_le _).trans (e x c)⟩
  exact bars_eq h.lift (Part.id m).snd.term

theorem WD.fee (a : WD u) (D : Job m) : m.Dfn (fun x => D.fee (u x)) :=
  a.size.add ((Dfn.const _).mul a.bars)


end
end Rank.Warp

