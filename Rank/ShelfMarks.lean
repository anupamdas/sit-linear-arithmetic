import Rank.ShelfTape
import Rank.ShelfScale
import Rank.ShelfClosure
import Rank.StockPlan

/-! Storage of a family of labels on the catalog and its guarded fields. -/

namespace Rank.Gap.Check.Shelf
open SIT Engine
noncomputable section

def piece (x : ℕ) (p : ℕ × ℕ) : ℕ :=
  (show ℕ from field (m := std) x p.1 p.2) + 2^p.2

def expanded (ys : List ℕ) (u : ℕ) := ys ++
  pairs piece ys (pairs Prod.mk (List.range (u+1)) (List.range (u+1)))

theorem expanded_mem {ys : List ℕ} {u x i j : ℕ} (a : x ∈ ys) (e : i ≤ u) (f : j ≤ u) :
    piece x (i,j) ∈ expanded ys u :=
  List.mem_append_right _ (pairs_mem.mpr ⟨x,a,(i,j),pairs_mem.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le e),j,List.mem_range.mpr (Nat.lt_succ_of_le f),rfl⟩,rfl⟩)

theorem expanded_width {ys : List ℕ} {u : ℕ} (a : ∀ x ∈ ys, width x ≤ u)
    (x : ℕ) (e : x ∈ expanded ys u) : width x ≤ u+20 := by
  rcases List.mem_append.mp e with b|b
  · exact (a x b).trans (Nat.le_add_right ..)
  obtain ⟨z,_,p,h,rfl⟩ := pairs_mem.mp b
  obtain ⟨i,_,j,t,rfl⟩ := pairs_mem.mp h
  exact piece_width (x := field (m := std) z i j) (field_slice (m := std) z i j).1
    (Nat.le_of_lt_succ (List.mem_range.mp t))

theorem expanded_length {ys : List ℕ} {u b : ℕ}
    (a : 8 ≤ b) (e : u ≤ b) (h : ys.length ≤ b*b+1) :
    5*(expanded ys u).length ≤ cap b+1 := by
  simp only [expanded,List.length_append,pairs_length,List.length_range]
  exact room_labels a e h

theorem logic_table {P : Signal} (p : SourceStock P)
    {ys : List ℕ} {u b : ℕ} (a : 8 ≤ b) (e : u ≤ b) (h : ys.length ≤ b*b+1)
    (t : ∀ x ∈ ys, width x ≤ u) (g : 0 ∈ ys) :
    let n := cap b
    let w := u+20
    ∃ q : ℕ, width q ≤ (n+n+2)*w ∧
      P std (has (m := std) n w q) ∧
      ∀ x ∈ ys, has (m := std) n w q 0 x ∧
        ∀ i j : ℕ, i ≤ u → j ≤ u → has (m := std) n w q 0 (piece x (i,j)) := by
  classical
  let us := expanded ys u
  obtain ⟨R,l,r,pr⟩ := p (fun x => x ∈ us)
  let all := pairs Prod.mk (List.range 5) us
  let xs := all.filter (fun v => decide (R v.1 v.2))
  have ok (i x : ℕ) : (i,x) ∈ xs ↔ R i x := by
    simp only [xs,List.mem_filter,decide_eq_true_eq]
    refine ⟨fun h => h.2,fun b => ⟨?_,b⟩⟩
    obtain ⟨d,f⟩ := r _ _ b
    exact pairs_mem.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le f),x,d,rfl⟩
  have lg : xs.length ≤ cap b+1 := by
    apply (List.length_filter_le _ _).trans
    simp only [all,pairs_length,List.length_range]
    exact expanded_length a e h
  have ne : xs ≠ [] := by
    have d : (0,0) ∈ xs := (ok _ _).mpr (by rw [l]; exact List.mem_append_left _ g)
    intro q
    rw [q] at d
    exact List.not_mem_nil d

  have bd (i x : ℕ) (f : (i,x) ∈ xs) : width i ≤ u+20 ∧ width x ≤ u+20 := by
    obtain ⟨d,j⟩ := r _ _ ((ok i x).mp f)
    exact ⟨(len_le i).trans (by omega),expanded_width t _ d⟩
  obtain ⟨q,y,cert⟩ := pack_tape xs lg ne bd
  have eq : has (m := std) (cap b) (u+20 : ℕ) q = R := by
    funext i x
    apply propext
    unfold has
    rw [std_cast]
    exact (cert x i).trans (ok i x)
  refine ⟨q,y,?_,?_⟩
  · rw [eq]
    exact pr
  · intro x ex
    rw [eq,l]
    exact ⟨List.mem_append_left _ ex,fun _ _ ei ej => expanded_mem ex ei ej⟩

end
end Rank.Gap.Check.Shelf
