import Rank.Delta

/-!
# The fixed 32-tuple in the literal functional formula
-/

namespace Rank.Engine

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics Blocks.Parser
noncomputable section
variable {m : Engine} {r : m.Page} {i v : m.X}

open Blocks.Plain

theorem Setup.chunks (s : Setup r) (n : ℕ) (t : ℕ → m.X) (f : (ℕ → m.X) → Prop) :
    r.chunks n t f ↔ ∃ u : ℕ → m.X,
      (∀ j, j < n → m.R.len (u j) ≤ r.ell) ∧ (∀ j, u (n+j) = t j) ∧ f u := by
  induction n generalizing t with
  | zero =>
    rw [Region.chunks]
    constructor
    · exact fun h => ⟨t,fun _ e => (Nat.not_lt_zero _ e).elim,by simp,h⟩
    · rintro ⟨u,_,e,h⟩
      have eq : u = t := funext (by simpa using e)
      exact eq ▸ h
  | succ n ih =>
    rw [Region.chunks,someL]
    simp only [bothL,lle,llen,ih]
    constructor
    · rintro ⟨x,_,a,u,g,l,h⟩
      refine ⟨u,?_,?_,h⟩
      · intro j b
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with rfl|d
        · simpa [l 0,push] using (show m.R.len (u (j+0)) ≤ r.ell by rw [l]; exact a)
        exact g _ d
      · intro j
        rw [Nat.add_right_comm,Nat.add_assoc,l]
        rfl
    · rintro ⟨u,b,l,h⟩
      have z := b n (Nat.lt_succ_self _)
      refine ⟨u n,s.power_cap z,z,u,fun j g => b j (Nat.lt_succ_of_lt g),?_,h⟩
      intro j
      cases j with
      | zero => rfl
      | succ j =>
        rw [← Nat.add_assoc,Nat.add_right_comm]
        exact l _

theorem Setup.tuple (s : Setup r) (t : ℕ → m.X) :
    r.tupleBit t i ↔ ∃ j : ℕ, j < 32 ∧ ∃ d, d < r.ell ∧
      i = (j:m.X)*r.ell+d ∧ Sharp.Bit m.R (t j) d := by
  read_terms [Region.tupleBit,List.mem_range,inside ((em _).trans s.mroom)]

theorem chunk_address (_l : 0 < v) (i : m.X) (n : ℕ) (b : i < (n:m.X)*v) :
    ∃ j : ℕ, j < n ∧ ∃ d, d < v ∧ i = (j:m.X)*v+d := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul] at b; exact (b (nn _)).elim
  | succ n ih =>
    rcases lt_or_ge i ((n:m.X)*v) with h|h
    · obtain ⟨j,a,d,y,x⟩ := ih h
      exact ⟨j,Nat.lt_succ_of_lt a,d,y,x⟩
    obtain ⟨d,g⟩ := diff h
    rw [Nat.cast_succ,add_mul,one_mul] at b
    exact ⟨n,Nat.lt_succ_self _,d,by counting,g.symm⟩

theorem Setup.cut_chunks (s : Setup r) (w : m.X) :
    ∃ t : ℕ → m.X, (∀ j, j < 32 → m.R.len (t j) ≤ r.ell) ∧
      (∀ j, t (32+j) = 0) ∧
      ∀ i, i < 32*r.ell → (r.tupleBit t i ↔ Sharp.Bit m.R w i) := by
  choose z h using fun j : ℕ => slice_exists w ((j:m.X)*r.ell) (Setup.small_ell r)
  let t (j : ℕ) := if j < 32 then z j else 0
  refine ⟨t,?_,?_,?_⟩
  · intro j l
    simpa only [t,if_pos l] using (h j).1
  · exact fun j => if_neg (by omega)
  intro i l
  rw [s.tuple]
  constructor
  · rintro ⟨j,a,d,b,rfl,p⟩
    exact ((h j).2 _ b).mpr (by simpa only [t,if_pos a] using p)
  · intro p
    obtain ⟨j,a,d,b,e⟩ := chunk_address s.ep i 32 l
    exact ⟨j,a,d,b,e,by
      rw [e] at p
      simpa only [t,if_pos a] using ((h j).2 _ b).mp p⟩


end
end Rank.Engine

