import Rank.Binaries

/-!
# Definable arithmetic tables of descriptions
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


theorem result_elem (a : m.Dfn i) (b : m.Dfn j) (c : m.Dfn k) :
    WD (fun x => result (fetch (i x) (j x)) (k x)) := by
  unfold result push
  have dg : m.E (fun x => digit (k x) = true) := by
    simp only [digit,decide_eq_true_eq]
    exact (c.eq ((Dfn.const 2).mul c.half)).neg
  apply WD.split (c.eq (Dfn.const 0)) (WD.fixed _)
  apply WD.cat _ (fetch_elem a b c.half)
  have e := WD.split dg (WD.fixed ((W0 m).R.word (front true)))
      (WD.fixed ((W0 m).R.word (front false)))
  convert e using 1
  funext x
  cases digit (k x) <;> simp

def Filled (z w n : m.X) :=
  ∀ j, j < n → fetch z w j = result (fetch z w) j

theorem filled_elem (a : m.Dfn i) (b : m.Dfn j) (c : m.Dfn k) :
    m.E (fun x => Filled (i x) (j x) (k x)) :=
  c.all_lt (r := fun x t => fetch (i x) (j x) t = result (fetch (i x) (j x)) t)
    ((fetch_elem a.lift b.lift (Part.id m).snd.term).eq
      (result_elem a.lift b.lift (Part.id m).snd.term))

def fill (w i : m.X) := ∃ z, z < twoPow (i*w) ∧ Filled z w i

theorem fill_elem (w : m.X) : m.E (fill w) :=
  ((Part.id m).term.mul (Dfn.const w)).twoPow.ex_lt
    (r := fun i z => Filled z w i)
    (filled_elem (Part.id _).snd.term (.const _) (Part.id _).fst.term)


end
end Rank.Gap

