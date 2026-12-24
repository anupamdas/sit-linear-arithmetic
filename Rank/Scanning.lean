import Rank.Scan

/-!
# Induction, least search and bit comprehension

Only the last of these uses successor induction beyond a length.
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {F : m.X → Prop} {n i x y : m.X}


theorem Scan.step_induction (f : m.Scan F) (b : Small n) (h : F 0)
    (s : ∀ j, j < n → F j → F (j+1)) : F n := by
  obtain ⟨l,d⟩ := f
  obtain ⟨Γ,σ,u,v,e⟩ := m.realize l
  obtain ⟨a,ha,pa⟩ := (d Γ.push Prod.snd (e.map Γ.ext) (Num.last m.R Γ)).test
  have eq (x : m.X) := pa _ _ (Ctx.assign v x)
  obtain ⟨w,ew⟩ := b
  exact (eq n).mp (Blocks.Weak.sharp_below m.basic m.poly ha Γ.next σ ew
    ((eq 0).mpr h) (fun j g r => (eq _).mpr (s j (step_iff.mp g) ((eq _).mp r))))

theorem Scan.up (f : m.Scan F) (b : Small n) (l : i ≤ n) (h : F i)
    (s : ∀ j, i ≤ j → j < n → F j → F (j+1)) : F n := by
  obtain ⟨z,rfl⟩ := diff l
  have t := f.pre ((Local.fixed i).add (Local.id m))
  refine t.step_induction (b.mono (le_add_self)) (by simpa) ?_
  intro j hj r
  simpa only [add_assoc] using s (i+j) le_self_add (by gcongr) r

theorem Scan.down (f : m.Scan F) (b : Small n) (l : i ≤ n) (h : F n)
    (s : ∀ j, i ≤ j → j < n → F (j+1) → F j) : F i := by
  by_contra fail
  refine f.neg.up b l fail ?_ h
  exact fun j a r g v => g (s j a r v)

theorem Scan.strong (f : m.Scan F) (b : Small n)
    (s : ∀ j, j ≤ n → (∀ k, k < j → F k) → F j) : F n := by
  let g (i : m.X) := ∀ k, k ≤ n → k ≤ i → F k
  have d : m.Scan g := b.all (b := fun i k => k ≤ i → F k)
    (((Local.last m).le (Local.id m).lift).imp (f.pre (Local.last m)))
  suffices g n from this n le_rfl le_rfl
  refine d.step_induction b ?_ ?_
  · exact fun k e z => s k e fun j l => ((not_lt_of_ge (nn j)) (l.trans_le z)).elim
  intro i hi prev k e z
  exact s k e fun j l => prev j (l.le.trans e) (next_iff.mp (l.trans_le z))

theorem Scan.least (f : m.Scan F) (b : Small n) (h : F n) :
    ∃ j, j ≤ n ∧ F j ∧ ∀ k, k < j → ¬F k := by
  by_contra fail
  apply f.neg.strong b _ h
  exact fun i l g r => fail ⟨i,l,r,g⟩

theorem Scan.comp (f : m.Scan F) (h : m.Upper) (b : Small n) :
    ∃ y : m.X, m.R.len y ≤ n ∧ ∀ i, i < n → (Sharp.Bit m.R y i ↔ F i) := by
  obtain ⟨l,d⟩ := f
  obtain ⟨Γ,_,_,v,e⟩ := m.realize l
  obtain ⟨w,ew⟩ := b
  exact Sharp.bitComp h (G := fun _ i => F i) v
    (fun {Δ _} f {i} t => d Δ i (e.map f) t) ew

theorem zero_small (m : Engine) : Small (0 : m.X) := ⟨0,nn _⟩

theorem one_small (m : Engine) : Small (1 : m.X) := ⟨1,m.basic.len_one.ge⟩

theorem Small.succ (h : Small x) : Small (x+1) := by
  obtain ⟨w,e⟩ := h
  refine ⟨w+w+1,?_⟩
  rw [show m.R.len (w+w+1) = m.R.len w + 1 from m.basic.len_odd _]
  exact (add_le_add_iff_right _).mpr e

theorem Small.add (h : Small x) (g : Small y) : Small (x+y) := by
  obtain ⟨w,u⟩ := h.succ
  obtain ⟨v,r⟩ := g.succ
  have a : 1 ≤ m.R.len w := le_add_self.trans u
  have b : 1 ≤ m.R.len v := le_add_self.trans r
  have hw : w ≠ 0 := by
    rintro rfl
    rw [show m.R.len (0 : m.X) = 0 from m.basic.len_zero] at a
    exact (zero_lt_one : (0 : m.X) < 1) a
  have hv : v ≠ 0 := by
    rintro rfl
    rw [show m.R.len (0 : m.X) = 0 from m.basic.len_zero] at b
    exact (zero_lt_one : (0 : m.X) < 1) b
  have c : m.R.len w + m.R.len v ≤ m.R.len (w*v)+1 :=
    Blocks.Weak.lower m.basic m.poly hw hv
  refine ⟨w*v, (add_le_add_iff_right (1:m.X)).mp ?_⟩
  rw [add_right_comm]
  exact (add_le_add u ((show y ≤ y+1 from le_self_add).trans r)).trans c

theorem nat_small (m : Engine) (i : ℕ) : Small (i : m.X) := by
  induction i with
  | zero => simpa using zero_small m
  | succ i ih => simpa only [Nat.cast_succ] using ih.succ

theorem Small.scale (h : Small x) (i : ℕ) : Small ((i:m.X) * x) := by
  induction i with
  | zero => simpa using zero_small m
  | succ i ih => simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add h

theorem Small.mult (h : Small x) (i : ℕ) : Small (x * (i:m.X)) := by
  rw [mul_comm]
  exact h.scale i


end
end Rank.Engine

