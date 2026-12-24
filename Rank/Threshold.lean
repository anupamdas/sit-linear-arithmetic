import Rank.Dimensions

/-!
# All scales are far above N and its standard multiples
-/

namespace Rank
open SIT
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {N u m r : K}

def Under (G : Grid A) (m : K) :=
  G.Beyond m G.R ∧ ∀ b, G.key b → G.Beyond m b

namespace Under

theorem less (h : Under G m) (e : r ≤ m) : Under G r :=
  ⟨h.1.less e,fun b k => (h.2 b k).less e⟩

theorem enlarge (h : Under G m) (l : Unlimited G.L) (p : 0 ≤ m) (s : Grid.Slow G r) :
    Under G (r*m) :=
  ⟨h.1.enlarge l p s,fun b k => (h.2 b k).enlarge l p s⟩

end Under

namespace Threshold

theorem under (q : Threshold G N u) (L : Atlas G P) : Under G N := by
  have v := mul_le_mul_of_nonneg_left q.len.high.le (A.ppos u).le
  rw [← A.padd q.len.z q.len.z] at v
  refine ⟨?_,?_⟩
  · obtain ⟨j,z,l,t⟩ := L.page
    exact ⟨u,q.len.z,q.big,v.trans ((A.pmono (A.add q.len.z q.len.z) z
      (by linarith [q.cut,q.len.pos])).trans t)⟩
  intro b k
  obtain ⟨T,s,rfl⟩ := (L.from_keys _).mp k
  exact ⟨u,q.len.z,q.big,v.trans ((A.pmono (A.add q.len.z q.len.z) T.zp
    (by linarith [q.cut,q.len.pos,L.exact_depth T s])).trans T.bound)⟩

theorem pages (q : Threshold G N u) (L : Atlas G P) (b : m ≤ N) : Under G (8*m) := by
  have e : Modest G.L 8 := by simpa only [Nat.cast_ofNat] using Modest.num 8 G.nl
  have s := Grid.Slow.of_modest (G := G) L.huge e (by norm_num)
  exact ((q.under L).enlarge L.huge q.len.xp.le s).less
    (mul_le_mul_of_nonneg_left b (by norm_num))

theorem masks (q : Threshold G N u) (L : Atlas G P) : Under G (G.L*G.L) := by
  have p := A.linear q.len.z (zero_le_one.trans q.len.pos)
  have v := (q.under L).less (show 1 ≤ N by linarith [q.len.low,q.len.pos])
  have h := Grid.Slow.of_modest (G := G) L.huge (.base _) (zero_le_one.trans G.nl)
  simpa only [mul_one] using v.enlarge L.huge zero_le_one (h.mul h L.huge)

end Threshold
end Rank

