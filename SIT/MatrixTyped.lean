import SIT.TypedTree
import SIT.MatrixLaws

/-!
# The matrix scan applies to all sorted internal trees

The last token of an arity tree cannot be a tick. Starting at any
bounded quantifier, the first decrease supplies a complete subtree
inside the given word. Its sort check supplies the two full names.
-/
namespace SIT.Scan.Grammar.Tallies
open Semantics.RingOps MatrixScan Words
open Param (Model)
variable {m : Model} {T : Tallies} {x : m.R.Word}

theorem form.endsScan (hx : T.form m x) : Ends x := by
  rintro p rfl
  have ar : (T.weight m).Arity (m.R.word [.tick]) 1 :=
    T.arity .tick (by decide)
  have e : (T.weight m).neg (m.R.word [.tick]) = (T.weight m).pos (m.R.word [.tick]) :=
    m.R.mul_cancel (m.R.word [.tick]).scale_ne ar.score
  exact hx.1.1.suffix_drop ar.one.ne (e ▸ m.R.refl _)

theorem form.closedScan (hx : T.form m x) : Closed x := by
  rintro p r rfl
  have ne : m.R.word [.bd] ⋄ r ≠ (m.R.stream m.ind).empty :=
    fun h => One.ne (a := m.R.word [.bd]) rfl ((m.R.stream m.ind).unit h).1
  obtain ⟨t,⟨q,hq⟩,ht⟩ := Weight.first_tree (T.unitDrop m) (T.minimum m)
    (Weight.clean_parts hx.1.1.clean).2 (hx.1.1.suffix_drop ne)
  obtain ⟨s,he,hs⟩ := token_left hq.symm ht.ne
  have hti : Inside t (p ⋄ m.R.word [.bd] ⋄ r) := ⟨p,q,by rw [hq]⟩
  obtain ⟨d,_,y,h,ha⟩ := hx.2 _ hti ⟨ht,.bd,by decide,s,he⟩
  obtain ⟨hd,rfl⟩ := Word.same_cut m.ind (he.symm.trans h) rfl
  cases (List.cons.inj (m.R.word_inj hd)).1
  obtain ⟨u,_,rfl,hu,v,w,rfl,hv,_⟩ := ha
  exact ⟨u,v,w ⋄ q,hu,hv,by rw [hs,assoc,assoc]⟩

theorem form.scan (hx : T.form m x) : Laws x (Bounded x) (Absent x) :=
  Laws.of_word hx.endsScan hx.closedScan

end SIT.Scan.Grammar.Tallies
