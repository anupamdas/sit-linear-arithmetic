import Rank.ShelfMarks
import Rank.Shelf

/-! Standard finite storage of a catalog and its auxiliary table. -/
namespace Rank.Gap.Check
open SIT Engine
noncomputable section

namespace Shelf

theorem standard_supply (P : Signal) (p : SourceStock P) (s : ℕ) (g : 2^20 ≤ s) :
    supplied (m := std) P s (2^(8*s) : ℕ) (fun j => (2^(show ℕ from j) : ℕ)) := by
  intro seed _
  let b := 2^(8*s)
  let n := cap b
  let u := s*s
  let w := u+20
  obtain ⟨e,_,a⟩ := enough g
  obtain ⟨H,d,short,fields,powers,small,mono,cat,xs,len,ok⟩ := catalog s seed g
  have lg : xs.length ≤ n+1 := len.trans (room_catalog a)
  have f : (0,0) ∈ xs := (ok _ _).mp (short 0 (Nat.zero_le _))
  have ne : xs ≠ [] := fun l => List.not_mem_nil (l ▸ f)
  have bound (l x : ℕ) (h : (l,x) ∈ xs) : l ≤ depth s ∧ width x ≤ u :=
    d _ _ ((ok l x).mpr h)
  have bd (l x : ℕ) (h : (l,x) ∈ xs) : width l ≤ w ∧ width x ≤ w := by
    obtain ⟨r,t⟩ := bound _ _ h
    have q := depth_le s
    have y : s ≤ s*s := by nlinarith
    unfold w u
    exact ⟨(len_le l).trans (by omega),t.trans (Nat.le_add_right ..)⟩
  obtain ⟨z,hz,read⟩ := pack_tape xs lg ne bd
  have eq : onShelf (m := std) n w z = H := by
    funext l x
    exact propext ((read x l).trans (ok l x).symm)

  let ys := xs.map Prod.snd
  have mem (x : ℕ) (h : H 0 x) : x ∈ ys :=
    List.mem_map.mpr ⟨(0,x),(ok _ _).mp h,rfl⟩
  have fw : ∀ x ∈ ys, width x ≤ u := by
    intro x h
    obtain ⟨⟨l,y⟩,v,rfl⟩ := List.mem_map.mp h
    exact (bound _ _ v).2
  have yl : ys.length ≤ b*b+1 := by simpa only [ys,List.length_map] using len
  obtain ⟨q,hq,pq,aux⟩ := logic_table p a e yl fw (mem _ (short 0 (Nat.zero_le _)))
  refine ⟨z,hz,q,hq,pq,?_⟩
  change contents (m := std) n w z q s seed b (fun j => (2^(show ℕ from j) : ℕ))
  unfold contents
  rw [eq]
  exact ⟨short,fields,(fun i h => powers i (Nat.lt_of_not_ge h)),small,mono,cat,fun x h => aux x (mem x h)⟩

end Shelf

theorem supplied_std (P : Signal) (h : SourceStock P) (s : ℕ) (u : 2^20 ≤ s) :
    ∃ t : ℕ, Shelf.width (Shelf.width t) ≤ 8*s+1 ∧ s*s ≤ Shelf.width t ∧
      8*s ≤ Shelf.width t ∧ Shelf.width t = 2^(8*s) ∧
      supplied (m := std) P s (Shelf.width t) (fun j => (2^(show ℕ from j) : ℕ)) := by
  obtain ⟨t,a,e⟩ := Shelf.scale s
  obtain ⟨g,b,_⟩ := Shelf.enough u
  refine ⟨t,a,g.trans_eq e.symm,b.trans_eq e.symm,e,?_⟩
  rw [e]
  exact Shelf.standard_supply P h s u

end
end Rank.Gap.Check
