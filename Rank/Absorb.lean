import Rank.Divergence

/-!
# Insignificance of polynomial factors in a logarithmic size
-/

namespace Rank
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} (G : Grid A) {u v x y z : K}

def Grid.Slow (x : K) :=
  0 ≤ x ∧ ∀ v, A.Z v → Modest v G.L → x ≤ A.P v

variable {G}

theorem Grid.Slow.of_modest (h : Unlimited G.L) (m : Modest G.L x) (l : 0 ≤ x) :
    G.Slow x := by
  refine ⟨l,fun v a b => ?_⟩
  obtain ⟨r,f⟩ := m
  exact f.trans (A.dominates a (h.down b) b r).le

theorem Grid.Slow.mul (h : G.Slow x) (e : G.Slow y) (l : Unlimited G.L) :
    G.Slow (x*y) := by
  refine ⟨mul_nonneg h.1 e.1,fun v a b => ?_⟩
  obtain ⟨t,z,_,w,m⟩ := A.interval_width (l.down b) 2 (by decide)
  have p := b.trans m
  have f := mul_le_mul (h.2 t z p) (e.2 t z p) e.1 (A.ppos t).le
  rw [Nat.cast_ofNat,two_mul] at w
  rw [←A.padd z z] at f
  exact f.trans (A.pmono (A.add z z) a w)

theorem Grid.Beyond.enlarge (h : G.Beyond x y) (l : Unlimited G.L)
    (hx : 0 ≤ x) (d : G.Slow z) : G.Beyond (z*x) y := by
  obtain ⟨v,a,b,c⟩ := h
  obtain ⟨t,g,_,w,m⟩ := A.interval_width (l.down b) 2 (by decide)
  have p := b.trans m
  refine ⟨t,g,p,?_⟩
  rw [Nat.cast_ofNat,two_mul] at w
  have f := mul_le_mul_of_nonneg_left (d.2 t g p) (A.ppos t).le
  rw [←A.padd g g] at f
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (f.trans (A.pmono (A.add g g) a w)) hx).trans c

theorem Grid.Beyond.tiny (h : G.Beyond x y) (lg : Unlimited G.L) (lx : 1 ≤ x) :
    Tiny y G.L := by
  obtain ⟨v,z,m,b⟩ := h
  have e := le_mul_of_one_le_right (A.ppos v).le lx
  intro n
  rw [abs_of_nonneg (zero_le_one.trans G.nl)]
  exact (A.dominates z (lg.down m) m n).trans_le (e.trans b)

namespace Trail

theorem Sized.depth {T : Trail A} (h : Sized G T) :
    G.Beyond 1 T.final := ⟨_,T.zp,h,by rw [mul_one]; exact T.bound⟩

theorem depth_top {T : Trail A} (j : K) (z : A.Z j)
    (upper : G.L ≤ 2*j+1) (t : A.P j ≤ G.R) (m : ℕ)
    (lo : 16*A.P T.h ≤ G.L + (m:K)) (h : Sized G T) :
    G.Beyond T.final G.R := by
  have ht : A.Z (1+5*A.P T.h) := by simpa only [Nat.cast_ofNat] using A.zi 5 T.hz T.deep.pos.le
  have u := T.large (m+3)
  rw [Nat.cast_add,Nat.cast_ofNat] at u
  have e := A.pmono (A.add T.zp ht) z (by linarith [A.ppos T.h])
  rw [A.padd T.zp ht] at e
  exact ⟨_,T.zp,h,(mul_le_mul_of_nonneg_left (by linarith [T.high] :
    T.final ≤ A.P (1+5*A.P T.h)) (A.ppos _).le).trans (e.trans t)⟩

end Trail
end Rank
