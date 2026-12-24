import Blocks.Changes

/-!
# Sufficient conditions on a positive example

A source need only have its last two separators in one piece and no
earlier separator at a piece end. These hypotheses are imposed on the
positive examples alone.
-/
namespace Blocks.Plain
open SIT Blocks.Rank Blocks.Search Blocks.Stream

def Intact (s : Chunk) :=
  s.claim.len+2 ≤ span s-finalAt s ∧
  ∀ i, width s ∣ i → i+width s < span s → (text s)[i+width s-1]? ≠ some sep

variable {s z : Chunk} {p : List Digit} {i h d : Nat}

theorem start_digit (hi : i + h < (text s).length) (hh : 0 < h) :
    (chunk (text s) h i)[0]? = (text s)[i+h-1]? := by
  let t := ((text s).drop i).take h
  have g : t.length = h := by simp only [t,List.length_take,List.length_drop]; omega
  rw [chunk,List.getElem?_take_of_lt hh,
    List.getElem?_append_left (by unfold slab; rw [List.length_reverse,g]; omega)]
  change t.reverse[0]? = _
  rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),List.getElem_reverse,
    ← List.getElem?_eq_getElem,g,Nat.sub_zero]
  unfold t
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,
    show i+(h-1) = i+h-1 by omega]

theorem final_of_lead (a : Intact s)
    (hp : p ∈ parts (text s) (width s)) (e : p[0]? = some sep) : p = ending s := by
  obtain ⟨i,hi,hd,rfl⟩ := mem_parts.mp hp
  have h := Nat.dvd_of_mod_eq_zero hd
  have le : span s ≤ i + width s := by
    apply Nat.le_of_not_gt
    intro g
    rw [start_digit (by rw [text_length]; exact g) (width_pos s)] at e
    exact a.2 i h g e
  rw [text_length] at hi
  unfold ending finalAt
  rw [aligned_eq (width_pos s) h (by omega) (by omega)]

theorem identify (a : Intact s) (hk : s.claim.len+2 ≤ d)
    (hp : p ∈ parts (text s) (width s))
    (e : p.take d = (ending z).take d) : s.claim = z.claim := by
  have pos : 0 < d := by omega
  have eq := congrArg (fun x : List Digit => x[0]?) e
  simp only [List.getElem?_take_of_lt pos,first_separator] at eq
  rw [final_of_lead a hp eq] at e
  have h : List.IsPrefix (tag s.claim) ((ending s).take d) :=
    List.prefix_take_iff.mpr ⟨tag_full a.1,by rwa [tag_length]⟩
  rw [e] at h
  exact export_eq (List.prefix_take_iff.mp h).1

end Blocks.Plain

