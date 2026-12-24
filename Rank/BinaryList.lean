import Rank.BinaryColumns

/-!
# Existence and uniqueness of the descriptions on arbitrary inputs
-/

namespace Rank.Gap

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print Rank.Warp
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} [Engine.Wide m] {s n i j k x y z u v a b d : m.X} {w p q r t : T m}


theorem result_eq {f g : m.X → T m} (h : ∀ j, j < i → f j = g j) :
    result f i = result g i := by
  unfold result
  split
  · rfl
  · next z => rw [h _ (shorter z)]

theorem Filled.bound (g : Filled z u n) (l : i < n) :
    size (fetch z u i) ≤ maximum i := by
  have p : m.E (fun j => size (fetch z u j) ≤ maximum j) :=
    (fetch_elem (.const _) (.const _) (Part.id m).term).size.le
      ((Dfn.const _).mul ((Part.id m).term.len.add (Dfn.const 1)))
  refine p.strong ?_
  intro j a e
  rw [g j (a.trans_lt l)]
  exact result_bound e

theorem Filled.unique (g : Filled z u n) (h : Filled x v k) (l : i < n) (b : i < k) :
    fetch z u i = fetch x v i := by
  have p : m.E (fun j => fetch z u j = fetch x v j) :=
    (fetch_elem (.const _) (.const _) (Part.id m).term).eq
      (fetch_elem (.const _) (.const _) (Part.id m).term)
  refine p.strong ?_
  intro j a e
  rw [g j (a.trans_lt l),h j (a.trans_lt b)]
  exact result_eq e

def spanWidth (i : m.X) := 4*maximum i+1

theorem full (n : m.X) : fill (spanWidth n) (n+1) := by
  apply (fill_elem _).up (nn _)
  · exact ⟨0,twoPow_pos _,fun j e => (e (nn _)).elim⟩
  intro i _ a l
  obtain ⟨z,b,g⟩ := l
  have h : m.R.len (result (fetch z (spanWidth n)) i).code ≤ spanWidth n := by
    rw [word_len,spanWidth]
    apply add_le_add_right
    refine mul_le_mul_of_nonneg_left ((result_bound fun j t => g.bound t).trans ?_) (nn _)
    exact mul_le_mul_of_nonneg_left (add_le_add_right (lmono (next_iff.mp a)) _) (nn _)
  let w := spanWidth n
  obtain ⟨v,t,r,e⟩ := fetch_append ((le_twoPow ..).mpr b) h
  refine ⟨v,(le_twoPow ..).mp t,?_⟩
  intro j y
  have k := next_iff.mp y
  rw [result_eq (g := fetch z w) (fun l a => e l (a.trans_le k))]
  rcases k.eq_or_lt with rfl | s
  · exact r
  exact (e _ s).trans (g _ s)

def number (x : m.X) : T m :=
  fetch (full x).choose (spanWidth x) x

theorem Filled.output (h : Filled z u n) (l : i < n) : number i = fetch z u i :=
  (full i).choose_spec.2.unique h (lt_add_one _) l

theorem number_eq (i : m.X) : number i = result number i := by
  have e := (full i).choose_spec.2
  exact (e _ (lt_add_one i)).trans (result_eq fun _ b => (e.output (b.trans (lt_add_one _))).symm)

theorem number_size (i : m.X) : size (number i) ≤ maximum i :=
  (full i).choose_spec.2.bound (lt_add_one _)

theorem number_zero (m : Engine) [Engine.Wide m] : number (0:m.X) = start m := by
  rw [number_eq,result,if_pos rfl]

theorem number_ne (h : x ≠ 0) : number x = push (digit x) (number (m.R.half x)) := by
  rw [number_eq,result,if_neg h]


end
end Rank.Gap

