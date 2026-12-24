import Rank.Threshold

/-!
# Page suffix fields force a short block to have logarithmic size
-/

namespace Rank
open SIT SIT.FragBuss
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {R : Ops D}
  {a m l N u r v : K}

theorem root_bound (p : 0 < m) (q : v*v ≤ 2*m) (h : Modest v m) (G : Grid A) :
    Modest G.L m := by
  obtain ⟨k,l⟩ := h
  have s := mul_self_le_mul_self p.le l
  have t := mul_le_mul_of_nonneg_left q (mul_self_nonneg (k:K))
  have e : m ≤ ((2*k*k:ℕ):K) := by
    apply le_of_mul_le_mul_right _ p
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  exact (Modest.num _ G.nl).mono e

structure Page (A : Binary K) (m l r : K) : Prop where
  len : A.Length m l
  lower : l+3 ≤ r
  upper : ∃ j, A.Z j ∧ j+j ≤ l ∧ r ≤ A.P j+(2*l+3)

theorem Page.rp (p : Page A m l r) : 0 < r := by linarith [p.len.pos,p.lower]

theorem Page.close (p : Page A m l r) (f : Modest G.n m)
    (e : Modest (8*r) (4*m)) : Modest G.L m := by
  obtain ⟨j,z,v,g⟩ := p.upper
  obtain ⟨k,t⟩ := e
  have lm := p.len.modest f
  by_cases h : A.P j ≤ 2*l + 3
  · have h3 := Modest.num 3 G.nl
    rw [Nat.cast_ofNat] at h3
    have rl : Modest G.L r := ((lm.add lm).add h3).add ((lm.add lm).add h3) |>.mono
      (by linarith)
    apply Modest.trans _ rl
    exact ⟨k*2,by rw [Nat.cast_mul,Nat.cast_ofNat]; linarith⟩
  have a := (A.pmono (A.add z z) p.len.z v).trans p.len.low
  rw [A.padd z z] at a
  apply root_bound p.len.xp a _ G
  have d : r ≤ 2*A.P j := by linarith [lt_of_not_ge h]
  exact ⟨k*4,by rw [Nat.cast_mul,Nat.cast_ofNat]
                linarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg k)]⟩

def Pages (A : Binary K) (x a m l r : K) :=
  ∀ j, A.Z j → 0 ≤ j → j*r < m → A.Lit x (a+8*(j*r)) (l+3)

namespace Face
variable {V : Face A R} {x : D}

theorem page_net (p : Page A m l r) (g : Pages A (V.val x) a m l r) :
    V.Net x a (4*m) (8*r) := by
  intro i hi
  have rp : 0 < 8*r := mul_pos (by norm_num) p.rp
  let j := A.fl (V.val i/(8*r))
  have y : j*(8*r) ≤ V.val i := (le_div_iff₀ rp).mp (A.floor_le _)
  have z : V.val i < (j+1)*(8*r) := (div_lt_iff₀ rp).mp (A.floor_gt _)
  have nn : 0 ≤ j := A.floor_nn (div_nonneg (V.nn _) rp.le)
  obtain ⟨k,fl,t,w⟩ := V.lit_flip
    (g j (A.floor_int _) nn (by linarith [p.len.xp]))
  refine ⟨k,fl,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith [p.lower]

theorem page_small (L : Atlas G P) (b : Threshold G N u) (e : m < N)
    (f : Modest G.n m) (h : V.present G x)
    (p : Page A m l r) (g : Pages A (V.val x) a m l r) : Modest G.L m := by
  have d := (b.pages L e.le).less (show 4*m ≤ 8*m by linarith [p.len.xp])
  rcases short_net L.scales h (page_net p g) d.1 d.2 (by linarith [p.rp]) with z|z
  · exact z.mono (by linarith [p.len.xp])
  exact p.close f z

end Face
end Rank

