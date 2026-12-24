import Rank.TextGraph

/-!
# Elementary syntax, assumptions and derivations at arbitrary ambient words
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


open Sharp Sharp.Uniform

abbrev Dual := ∀ d : Sharp.World, d.R.Word → d.R.Word → Prop
def TwoDef (F : Dual) := ∀ {Γ : Uniform.Ctx} {p a : WFn Γ},
    WNum Γ p → WNum Γ a → Uniform.Pred Γ (fun d x => F d (p d x) (a d x))

theorem WD.test2 (h : WD u) (k : WD v) {F : Dual} (p : TwoDef F) :
    m.E (fun x => F (W0 m) (u x) (v x)) := by
  have pred : Uniform.Pred twoInputs (fun d x =>
      ∃ a : d.R.Word, a.code = x.1 ∧ ∃ b : d.R.Word, b.code = x.2 ∧ F d a b) := by
    refine Uniform.firstInput.readWord (Γ := Uniform.twoInputs) (F := fun d x a => ∃ b : d.R.Word, b.code = x.2 ∧ F d a b) ?_
    intro Δ r e a ha
    refine (Uniform.secondInput.lift e).readWord (Γ := Δ) (F := fun d x b => F d (a d x) b) ?_
    intro Ω s t w hw
    exact p (ha.lift t) hw
  obtain ⟨f,hf,s⟩ := pred
  let σ := fun x => Blocks.pair (u x).code (v x).code
  have t : ∀ i, m.Dfn (fun x => σ x i) := by
    intro i
    by_cases a : i=0 <;> simp only [σ,Blocks.pair,a,↓reduceIte]
    · exact h
    · exact k
  refine (sat_elem t hf).congr fun x => ?_
  rw [show m.R.sat (σ x) f ↔ _ from s (W0 m) (σ x) ((u x).code,(v x).code) ⟨rfl,rfl⟩]
  constructor
  · rintro ⟨a,g,b,e,ok⟩
    rwa [← eqcode.mpr g,← eqcode.mpr e]
  exact fun y => ⟨_,rfl,_,rfl,y⟩

theorem WD.test (h : WD u) {F : Sharp.Node.Test} (p : Matcher.Definable F) :
    m.E (fun x => F (W0 m) (u x)) :=
  h.test2 h (F := fun d x _ => F d x) (fun {_ _ _} hw _ => p hw)

theorem tests : Matcher.Defined Recast.labels := by
  have h := Sharp.Syntax.defined
  refine ⟨h.form,?_,h.name,fun Γ => WNum.word Γ [.imp],fun Γ => WNum.word Γ [.all]⟩
  intro Γ w hw
  exact h.run_def hw (ρ := fun d _ _ => d.R.word []) (fun _ => WNum.word Γ [])
    (queries .pind)

theorem WD.has (h : WD u) (k : WD v) : m.E (fun x => Warp.has (u x) (v x)) :=
  h.test2 k (F := fun d a b => d.stream.member a b) (fun {_ _ _} a b => a.member b)

theorem WD.holds (h : WD u) : m.E (fun x => Warp.holds (u x)) :=
  h.test (F := fun d => d.stream.good (d.stream.ok (Recast.labels d))) tests.good

theorem WD.accept (h : WD u) (k : WD v) : m.E (fun x => Warp.proves (u x) (v x)) :=
  h.test2 k (F := fun d => d.stream.accept (Recast.labels d)) tests.accept

theorem WD.legal (h : WD u) : m.E (fun x => Warp.legal (u x)) :=
  h.test (F := fun d => d.stream.clean) (fun {_ _} hw => hw.clean)

theorem WD.formed (h : WD u) : m.E (fun x => Formed (u x)) :=
  h.test (F := Grammar.tallies.form) (fun {_ _} hw => Grammar.tallies.form_def hw)

theorem WD.name (h : WD u) : m.E (fun x => (u x).isName) :=
  h.test (F := fun _ w => w.isName) (fun {_ _} hw => hw.isName)

theorem WD.guard (h : WD u) (k : WD v) (L : Fm) :
    m.E (fun x => Sharp.Syntax.Guard L (u x) (v x)) :=
  h.test2 k (F := fun _ => Sharp.Syntax.Guard L) (Sharp.Syntax.guard_def L)


end
end Rank.Warp

