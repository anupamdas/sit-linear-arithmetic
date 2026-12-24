import Rank.Ticks

/-!
# Elementary radius tests
-/

namespace Rank.Warp

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {A B : Type} [Variables m A] [Variables m B] [Boxed m A] [Boxed m B]
  {u v w f g a b c : A → T m} {i j k : A → m.X} {δ : Tok} {P Q : A → Prop}


omit [Engine.Wide m] in
theorem mult_iff (r y : m.X) : Mult r y ↔ ∃ k, k ≤ y ∧ y=k*r := by
  refine ⟨?_,fun ⟨k,_,e⟩ => ⟨k,e⟩⟩
  rintro ⟨k,rfl⟩
  rcases (nn r).eq_or_lt with e|h
  · rw [← e,mul_zero]; exact ⟨_,le_rfl,by rw [mul_zero]⟩
  exact ⟨_,k_le h _,rfl⟩

theorem mult_elem (h : m.Dfn i) (g : m.Dfn j) : m.E (fun x => Mult (i x) (j x)) := by
  simp only [mult_iff]
  words_elem

theorem near_elem (h : m.Dfn i) (g : m.Dfn j) (e : m.Dfn k) :
    m.E (fun x => Near (i x) (j x) (k x)) := by
  have r (i j k : m.X) : Near i j k ↔ ∃ y, y ≤ k+j ∧ Mult i y ∧ k ≤ y+j :=
    exists_congr fun _ => and_left_comm
  simp only [r,mult_iff]
  words_elem
  exact h.lift.lift

theorem token_elem (h : m.Dfn i) (g : m.Dfn j) (d : Tok) :
    m.E (fun x => m.lang.token (i x) (j x) d) := by
  simp only [token,nibble]
  words_elem

theorem band_elem (h : m.Dfn i) (k : m.Dfn j) (g : WD u) :
    m.E (fun x => Band (i x) (j x) (u x)) :=
  (near_elem h k g.size).and
    (g.size.all_lt (r := fun x y => ¬m.lang.token (u x).code y .tick → Near (i x) (j x) y)
      ((token_elem g.code.lift (Part.id _).snd.term _).neg.imp
        (near_elem h.lift k.lift (Part.id _).snd.term)))

theorem WD.var (h : m.Dfn i) : WD (fun x => Warp.var (i x)) := by
  unfold Warp.var ticks
  words_elem


end
end Rank.Warp

