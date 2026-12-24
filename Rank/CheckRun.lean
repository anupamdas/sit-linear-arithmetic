import Rank.CheckNumerals

/-!
# Correctness of the numerical spelling graph including nonstandard inputs
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} [Engine.Wide m] {x y z n i j w u v : m.X}


open Rank.Print

theorem literal (m : Engine) [Engine.Wide m] (ts : List Tok) :
    (pack ts:m.X) = ((W0 m).R.word ts).code := by
  rw [(W0 m).R.word_code,emb]

theorem zero_letter (m : Engine) [Engine.Wide m] :
    (code (.atom (.zero 0)) : m.X) = (number (0:m.X)).code := by
  rw [number_zero]
  exact literal m _

theorem front_letter (x : m.X) (b : Bool) :
    concatenate (pack (front b)) (number x).code = (push b (number x)).code := by
  rw [literal,join_code]
  rfl

theorem recurrence_step (g : ∀ j, j < i → entry z w j = (number j).code) :
    recurrence z w i ↔ entry z w i = (number i).code := by
  unfold recurrence
  by_cases e : i=0
  · subst i
    simp only [zero_letter,ne_eq,not_true_eq_false,forall_const,false_implies,and_true]
  rw [number_ne e,g _ (shorter e),front_letter,front_letter]
  by_cases t : i=2*m.R.half i
  · rw [show digit i = false from decide_eq_false (not_not.mpr t)]
    exact ⟨fun h => (h.2 e).1 t,fun h => ⟨fun z => (e z).elim,fun _ =>
      ⟨fun _ => h,fun u => (u t).elim⟩⟩⟩
  rw [show digit i = true from decide_eq_true t]
  exact ⟨fun h => (h.2 e).2 t,fun h => ⟨fun z => (e z).elim,fun _ =>
    ⟨fun u => (t u).elim,fun _ => h⟩⟩⟩

theorem runs_all : runs z n ↔ ∀ i, i ≤ n → entry z (spanWidth n) i = (number i).code := by
  have t : m.E (fun i => entry z (spanWidth n) i = (number i).code) := by
    simp only [entry_cell]
    exact (cell_elem (.const _) (.const _) (Part.id _).term).eq (numerals (Part.id _).term).code
  constructor
  · intro p i l
    exact t.strong (fun j h r => (recurrence_step r).mp (p j (h.trans l)))
  intro e i l
  exact (recurrence_step (fun j v => e j (v.le.trans l))).mpr (e i l)

theorem spells_exact : spellsNumber n x ↔ x = (number n).code := by
  constructor
  · rintro ⟨z,_,p,rfl⟩
    exact runs_all.mp p n le_rfl
  rintro rfl
  obtain ⟨z,l,t⟩ := full n
  have r (i : m.X) (a : i ≤ n) : entry z (spanWidth n) i = (number i).code := by
    have v := t.output (next_iff.mpr a)
    rw [entry_cell,v,Warp.fetch]
    refine (read_text ?_).symm
    by_contra e
    have g := (number_form i).1.1.ne
    rw [v,Warp.fetch,Warp.text,dif_neg e] at g
    exact g rfl
  exact ⟨z,(le_twoPow ..).mpr l,runs_all.mpr r,r n le_rfl⟩

theorem span_number (n : m.X) : m.R.len (number n).code ≤ spanWidth n := by
  rw [spanWidth,word_len]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (number_size _) (nn _)) _


end
end Rank.Gap.Check

