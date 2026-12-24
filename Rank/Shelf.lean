import Rank.ShelfStd
import Rank.ShelfSupport

/-! A bounded catalog for each standard seed. -/

namespace Rank.Gap.Check
open SIT Engine Shelf

theorem catalog (s seed : ℕ) (h : 2^20 ≤ s) :
    let b := 2^(8*s)
    let w := s*s
    let k : ℕ := (show ℕ from std.R.len (std.R.len (std.R.len s))) + 4
    ∃ R : ℕ → ℕ → Prop,
      (∀ l x, R l x → l ≤ k ∧ std.R.len x ≤ w) ∧
      (∀ x, x ≤ b → R 0 x) ∧
      (∀ i j : ℕ, i ≤ 8*s → j ≤ 8*s → R k (field (m := std) seed i j)) ∧
      (∀ i, i < w → R k (2^i)) ∧
      (∀ x, x ≤ s → R k x) ∧
      (∀ l x, R (l+1) x → R l x) ∧
      (∀ l x y, R (l+1) x → R (l+1) y →
        std.R.len (concatenate (m := std) x y) ≤ w → R l (concatenate (m := std) x y)) ∧
      ∃ f : List (ℕ × ℕ), f.length ≤ b*b+1 ∧ ∀ l x, R l x ↔ (l,x) ∈ f := by
  let parts : ℕ → ℕ → ℕ := field (m := std) seed
  let cat : ℕ → ℕ → ℕ := concatenate (m := std)
  exact ⟨kept parts cat s,fun _ _ g => ⟨g.1,g.2.1⟩,kept_short _ _ _ h,
    kept_field _ _ _ h (fun i j => (field_slice (m := std) seed i j).1),kept_pow _ _ _,
    kept_small _ _ _ h,kept_mono _ _ _,kept_pair _ _ _,support _ _ _ h⟩

end Rank.Gap.Check
