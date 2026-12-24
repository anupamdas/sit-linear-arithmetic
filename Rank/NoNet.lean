import Rank.Missing
import Rank.Scales

/-!
# A supplied tape cannot cover a separated interval too finely

Net is measured at every integer position of the interval, endpoints
included. Both the width and the mesh may be nonstandard.
-/

namespace Rank
open Finset SIT SIT.FragBuss
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {H a s : K} {R : Ops D}

namespace Face
variable (V : Face A R) {x : D}

def Net (x : D) (a H s : K) :=
  ∀ i, V.val i ≤ H → ∃ j, flip (R := R) x j ∧ |V.val j - (a+V.val i)| ≤ s

theorem Net.shorten {V : Face A R} {e : K} (h : V.Net x a H s) (l : e ≤ H) :
    V.Net x a e s := fun i m => h i (m.trans l)

theorem Net.relax {V : Face A R} {e : K} (h : V.Net x a H s) (l : s ≤ e) :
    V.Net x a H e := by
  intro i m
  obtain ⟨j,b,d⟩ := h i m
  exact ⟨j,b,d.trans l⟩

variable {V}

theorem integer_approx (V : Face A R) {r : K} (h : 0 ≤ r) :
    ∃ i, V.val i ≤ r ∧ r < V.val i+1 := by
  have f : 0 ≤ A.fl r := by
    apply le_of_not_gt
    intro e
    have := A.step (A.floor_int _) A.zero e
    linarith [A.floor_gt r]
  obtain ⟨i,e⟩ := V.full _ (A.floor_int r) f
  exact ⟨i,e.trans_le (A.floor_le r),by rw [e]; exact A.floor_gt _⟩

theorem no_net (c : Scales G) (h : Between G H) (t : Tiny H s)
    (m : V.present G x) : ¬V.Net x a H s := by
  obtain ⟨r⟩ := c.isolate h
  obtain ⟨u,v,l,w,wide,denied⟩ := V.missing G r.window ⟨x,m⟩ a
  intro f
  have sm : Tiny H 1 := by
    apply Modest.tiny (b := G.L) _ h.tiny
    rw [abs_one]
    exact (Modest.base _).mono G.nl
  have z := wide.lt r.hp
  have ww : Wide H 0 ((v-u)/2) := wide.quarter (by linarith)
  have d := (t.add sm).short ww
  have d' := (le_abs_self _).trans_lt d
  obtain ⟨i,i1,i2⟩ := V.integer_approx (show 0 ≤ (u+v)/2-a by linarith)
  obtain ⟨j,flipj,jv⟩ := f i (by linarith)
  obtain ⟨jl,ju⟩ := abs_le.mp jv
  exact denied j (by linarith) (by linarith) flipj

theorem net_near (c : Scales G) (ti : Tiny H G.L) (t : Tiny H s)
    (m : V.present G x) (net : V.Net x a H s) (e : G.Beyond H G.R) :
    ∃ b, G.key b ∧ ¬ G.Beyond b H ∧ ¬ G.Beyond H b := by
  by_contra no
  apply no_net c ⟨ti,e,?_⟩ t m net
  intro b h
  by_cases w : G.Beyond b H
  · exact Or.inl w
  exact Or.inr (Classical.byContradiction fun g => no ⟨b,h,w,g⟩)

theorem short_net (c : Scales G) (m : V.present G x) (net : V.Net x a H s)
    (e : G.Beyond H G.R) (all : ∀ b, G.key b → G.Beyond H b) (l : 0 ≤ s) :
    Modest G.L H ∨ Modest s H := by
  by_contra h
  have u : Tiny H G.L := by
    rw [Tiny,abs_of_nonneg (zero_le_one.trans G.nl)]
    exact fun n => lt_of_not_ge (fun z => h (.inl ⟨n,z⟩))
  have v : Tiny H s := by
    rw [Tiny,abs_of_nonneg l]
    exact fun n => lt_of_not_ge (fun z => h (.inr ⟨n,z⟩))
  exact no_net c ⟨u,e,fun b hb => Or.inr (all b hb)⟩ v m net

end Face
end Rank
