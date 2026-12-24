import Rank.Page

/-!
# The end mask prevents long runs of short proof segments
-/

namespace Rank
open SIT SIT.FragBuss SIT.Sharp
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {R : Ops D}
  {a m d N u : K}

theorem not_short (g : Unlimited a) : ¬ Modest a (a*a) := by
  rintro ⟨m,h⟩
  exact (not_le.mpr (mul_lt_mul_of_pos_right (g m) g.pos)) h

namespace Face
variable {V : Face A R} {x : D}

/-- At any occupied token position, a segment end occurs after at
most d tokens, including the current one. Its next bit is clear. -/
def Upcoming (V : Face A R) (x : D) (a m d : K) :=
  ∀ i, A.Z i → 0 ≤ i → i < m → ∃ j, Bit R x j ∧ ¬Bit R x (R.succ j) ∧
    a+i < V.val j+1 ∧ V.val j+1 ≤ a+i+d

theorem mask_net (p : Upcoming V x a m d) (z : A.Z m) (l : 0 < m) :
    V.Net x a m (d+2) := by
  intro i hi
  have b : ∃ k, A.Z k ∧ 0 ≤ k ∧ k < m ∧ k ≤ V.val i ∧ V.val i ≤ k+1 := by
    rcases hi.eq_or_lt with e|e
    · have t := A.step A.zero z l
      exact ⟨m-1,A.sub z A.one,by linarith,by linarith,by linarith,by linarith⟩
    exact ⟨_,V.int i,V.nn i,e,le_rfl,by linarith⟩
  obtain ⟨k,h,y,t,o,w⟩ := b
  obtain ⟨j,f,g,u,v⟩ := p k h y t
  exact ⟨j,fun h => g (h.mp f),abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem short_run (L : Atlas G P) (q : Threshold G N u)
    (h : V.present G x) (net : V.Net x a m d) (b : Modest G.L d) (p : 0 ≤ d) :
    Modest G.L m := by
  have below := (q.masks L).less (min_le_right m (G.L*G.L))
  have w : Modest G.L (min m (G.L*G.L)) :=
    (short_net L.scales h (net.shorten (min_le_left _ _)) below.1 below.2 p).elim
      id (fun g => g.trans b)
  rcases le_total m (G.L*G.L) with f|f
  · rwa [min_eq_left f] at w
  rw [min_eq_right f] at w
  exact (not_short L.huge w).elim

end Face
end Rank

