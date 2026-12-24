import Rank.ShelfClosure

/-! The finite catalog records (level, code) pairs passing the width restriction. -/

namespace Rank.Gap.Check.Shelf
open SIT

variable (parts cat : ℕ → ℕ → ℕ) (s : ℕ)

def kept (l x : ℕ) := l ≤ depth s ∧ width x ≤ s*s ∧
  ((l = 0 ∧ x ≤ 2^(8*s)) ∨ x ∈ level parts cat s (depth s - l))

theorem kept_start {x : ℕ} (a : width x ≤ s*s) (b : x ∈ start parts s) :
    kept parts cat s (depth s) x := by
  refine ⟨le_rfl,a,Or.inr ?_⟩
  rw [Nat.sub_self,level]
  exact b

theorem kept_high {l x : ℕ} (h : kept parts cat s (l+1) x) :
    x ∈ level parts cat s (depth s - (l+1)) :=
  h.2.2.resolve_left (by simp)

theorem kept_mono (l x : ℕ) (h : kept parts cat s (l+1) x) :
    kept parts cat s l x := by
  refine ⟨le_trans (Nat.le_succ _) h.1,h.2.1,Or.inr ?_⟩
  exact level_mono parts cat s (Nat.sub_le_sub_left (Nat.le_succ _) _) (kept_high _ _ _ h)

theorem kept_pair (l x y : ℕ) (h : kept parts cat s (l+1) x) (g : kept parts cat s (l+1) y)
    (a : width (cat x y) ≤ s*s) : kept parts cat s l (cat x y) := by
  have b := h.1
  refine ⟨le_trans (Nat.le_succ _) b,a,Or.inr ?_⟩
  rw [show depth s - l = depth s - (l+1) + 1 by omega,level]
  exact List.mem_append_right _ (pairs_mem.mpr ⟨x,kept_high _ _ _ h,y,kept_high _ _ _ g,rfl⟩)

theorem support (h : 2^20 ≤ s) :
    ∃ f : List (ℕ × ℕ), f.length ≤ 2^(8*s)*2^(8*s)+1 ∧
      ∀ l x, kept parts cat s l x ↔ (l,x) ∈ f := by
  classical
  let xs := pairs Prod.mk (List.range (depth s + 1)) (level parts cat s (depth s)) ++
    (List.range (2^(8*s)+1)).map (Prod.mk 0)
  have e : xs.length ≤ 2^(8*s)*2^(8*s)+1 := by
    simp only [xs,List.length_append,pairs_length,List.length_map,List.length_range]
    exact count_le h (final_bound parts cat s h)
  refine ⟨xs.filter (fun p => decide (kept parts cat s p.1 p.2)),
    (List.length_filter_le _ _).trans e,?_⟩
  intro l x
  simp only [List.mem_filter,decide_eq_true_eq]
  refine ⟨fun g => ⟨?_,g⟩,fun a => a.2⟩
  rcases g.2.2 with ⟨rfl,a⟩|a
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨x,List.mem_range.mpr (Nat.lt_succ_of_le a),rfl⟩)
  · exact List.mem_append_left _ (pairs_mem.mpr
      ⟨l,List.mem_range.mpr (Nat.lt_succ_of_le g.1),x,
        level_mono parts cat s (Nat.sub_le ..) a,rfl⟩)

theorem kept_short (h : 2^20 ≤ s) (x : ℕ) (e : x ≤ 2^(8*s)) : kept parts cat s 0 x := by
  refine ⟨Nat.zero_le _,?_,Or.inl ⟨rfl,e⟩⟩
  apply (FragBuss.standard_length_cut ..).mpr
  exact lt_of_le_of_lt e (Nat.pow_lt_pow_right (by decide : 1 < 2) (by nlinarith))

theorem kept_small (h : 2^20 ≤ s) (x : ℕ) (e : x ≤ s) : kept parts cat s (depth s) x := by
  refine kept_start parts cat s ((len_le _).trans (by nlinarith)) ?_
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_range.mpr (Nat.lt_succ_of_le e)))

theorem kept_pow (i : ℕ) (e : i < s*s) : kept parts cat s (depth s) (2^i) := by
  apply kept_start
  · exact (FragBuss.standard_length_cut ..).mpr (Nat.pow_lt_pow_right (by decide) e)
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr e,rfl⟩))

theorem kept_field (h : 2^20 ≤ s) (a : ∀ i j, width (parts i j) ≤ j) (i j : ℕ)
    (e : i ≤ 8*s) (g : j ≤ 8*s) : kept parts cat s (depth s) (parts i j) := by
  refine kept_start parts cat s ((a i j).trans (by nlinarith)) ?_
  exact List.mem_append_right _ (pairs_mem.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le e),
    j,List.mem_range.mpr (Nat.lt_succ_of_le g),rfl⟩)

end Rank.Gap.Check.Shelf
