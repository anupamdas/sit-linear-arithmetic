import Rank.LedgerGuard
import Rank.LedgerPass
import Rank.WinScale

/-! A standard finite join tree uses only a standard number of the available
levels. Descent along arbitrary model intervals uses bounded minimization. -/
namespace Rank.Gap.Check

open SIT SIT.Semantics SIT.Words Rank.Engine Rank.Warp Rank.Print
open scoped SIT.Sharp
noncomputable section
namespace Preparation
variable {m : Engine} [Engine.Wide m] {s t n i j k z u : m.X}
  {x y r : T m} {ys : List (T m)} {H : m.X → m.X → Prop}

structure Layers (H : m.X → m.X → Prop) (s : m.X) : Prop where
  elem : ∀ x, m.E (fun l => H l x)
  down : ∀ l x, H (l+1) x → H l x
  merge : ∀ l x y, H (l+1) x → H (l+1) y → m.R.len (concatenate x y) ≤ s*s →
    H l (concatenate x y)

def Tall (H : m.X → m.X → Prop) (x : m.X) := ∃ i, Large i ∧ H i x

theorem Layers.lower (d : Layers H s) (a : i ≤ j) (b : H j z) : H i z := by
  have p := d.elem z
  have q : m.E (fun u => i ≤ u ∧ H u z) :=
    ((Dfn.const i).le (Part.id m).term).and p
  obtain ⟨l,_,⟨t,g⟩,w⟩ := q.least (n := j) ⟨a,b⟩
  rcases t.eq_or_lt with rfl|e
  · exact g
  obtain ⟨r,rfl⟩ := Engine.pred ((nn i).trans_lt e)
  exact (w r (lt_add_one _) ⟨next_iff.mp e,d.down _ _ g⟩).elim

theorem Tall.floor (a : Tall H z) (d : Layers H s) : H 0 z := by
  obtain ⟨i,_,v⟩ := a
  exact d.lower (nn i) v

theorem Tall.concat (a : Tall H i) (b : Tall H j) (d : Layers H s)
    (e : m.R.len (concatenate i j) ≤ s*s) : Tall H (concatenate i j) := by
  obtain ⟨k,h,r⟩ := a
  obtain ⟨l,g,t⟩ := b
  have p : Large (min k l) := fun j => lt_min (h j) (g j)
  obtain ⟨n,q⟩ := Engine.pred (show 0 < min k l by simpa using p 0)
  rw [← q] at p
  exact ⟨n,pred_large p,d.merge n _ _ (d.lower (q.le.trans (min_le_left ..)) r)
    (d.lower (q.le.trans (min_le_right ..)) t) e⟩

omit [Engine.Wide m] in
theorem sum_linear (a : Linear s i) (b : Linear s j) : Linear s (i+j) := by
  obtain ⟨v,p⟩ := a
  obtain ⟨w,q⟩ := b
  exact ⟨v+w,by rw [Nat.cast_add,mul_add]; exact add_le_add p q⟩

theorem square (h : Large s) (a : Linear s (size x)) : m.R.len x.code ≤ s*s := by
  obtain ⟨k,b⟩ := a
  rw [word_len]
  have z : 1 ≤ s := by simpa using (h 1).le
  have e : 4*(k:m.X)+1 ≤ s := by simpa using (h (4*k+1)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (nn _))
  rw [mul_add,mul_one,mul_left_comm s 4]
  exact add_le_add (mul_le_mul_of_nonneg_left b (nn _)) z

theorem built (h : Large s) (d : Layers H s) (u : Linear s n)
    (p : ∀ x ∈ ys, size x ≤ s) (v : ∀ x ∈ ys, Tall H x.code)
    (q : ∀ x, x ≤ s → Tall H x) (g : ∀ i, i < s*s → Tall H (twoPow i))
    (r : Trim.Built n ys x) : Linear s (size x) ∧ Tall H x.code := by
  induction r with
  | short b => exact ⟨(self_linear s).mono (p _ b),v _ b⟩
  | name b c =>
    obtain ⟨i,rfl⟩ := var_index b
    have l := square h (u.mono c)
    have f : 4*i < s*s := by
      rw [word_len,var_size] at l
      counting
    refine ⟨u.mono c,?_⟩
    rw [← varCode] at l ⊢
    exact (g _ f).concat (q _ (h (pack [.v])).le) d l
  | lit ts =>
    rw [sw,← literal]
    exact ⟨(self_linear s).mono (h _).le,q _ (h _).le⟩
  | join _ _ e f =>
    have l := sum_linear e.1 f.1
    rw [← cat] at l
    have j := square h l
    refine ⟨l,?_⟩
    rw [← join_code] at j ⊢
    exact e.2.concat f.2 d j

end Preparation
end
end Rank.Gap.Check
