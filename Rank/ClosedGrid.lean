import Rank.Support

/-!
# Closure under the operations of the smash-free language

The bound on the length of a product is used only to fix the slack
for its active positions. No list of all carries is required.
-/

namespace Rank.Grid
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {x y i j k t : K}

theorem Fits.pair (a : G.Fits x) (b : G.Fits y) :
    ∃ w, A.Z w ∧ 1 ≤ w ∧ Modest G.n w ∧ x < A.P w ∧ y < A.P w := by
  obtain ⟨u,hu,lu,mu,ex⟩ := a
  obtain ⟨v,hv,lv,mv,ey⟩ := b
  refine ⟨u+v,A.add hu hv,by linarith,mu.add mv,ex.trans_le ?_,ey.trans_le ?_⟩
  · exact A.pmono hu (A.add hu hv) (by linarith)
  · exact A.pmono hv (A.add hu hv) (by linarith)

theorem Fits.add (a : G.Fits x) (b : G.Fits y) : G.Fits (x+y) := by
  obtain ⟨w,hw,lw,mw,hx,hy⟩ := a.pair b
  have m : Modest G.n 1 := (Modest.base _).mono G.one_n
  exact ⟨w+1,A.add hw A.one,by linarith,mw.add m,by rw [A.psucc hw]; linarith⟩

theorem Fits.mul (a : G.Fits x) (b : G.Fits y) (ly : 0 ≤ y) : G.Fits (x*y) := by
  obtain ⟨u,hu,lu,mu,ex⟩ := a
  obtain ⟨v,hv,lv,mv,ey⟩ := b
  refine ⟨u+v,A.add hu hv,by linarith,mu.add mv,?_⟩
  rw [A.padd hu hv]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ex.le ey ly (A.ppos u)

theorem short (G : Grid A) : Modest G.L 2 := by
  simpa only [Nat.cast_ofNat] using Modest.num 2 G.nl

theorem Holds.add (a : G.Holds x) (b : G.Holds y) : G.Holds (x+y) :=
  ⟨a.1.add b.1,(a.2.union b.2).near G.short (fun _ h => A.locate_add h)⟩

theorem Holds.sub (a : G.Holds x) (b : G.Holds y) (ly : 0 ≤ y) : G.Holds (x-y) :=
  ⟨a.1.mono (by linarith),(a.2.union b.2).near G.short (fun _ h => A.locate_sub h)⟩

theorem Fits.slack (a : G.Fits x) (lx : 0 ≤ x) :
    ∃ k, A.Z k ∧ 2 ≤ k ∧ Modest G.L (k+1) ∧
      ∀ i, A.active x i → (i+2)*2 < A.P k := by
  obtain ⟨t,ht,lt,mt,et⟩ := a
  have c := mt.add (G.short.trans ((Modest.base G.n).mono G.ln))
  obtain ⟨k,hk,lk,mk,ek⟩ := G.small_bound (c.add c)
  refine ⟨k+1,A.add hk A.one,by linarith,mk.add G.short |>.mono (by linarith),?_⟩
  intro i hi
  have l : i < t := by
    rcases A.active_below ht lx et hi with rfl|h <;> linarith
  rw [A.psucc hk]
  linarith [A.ppos k]

theorem Holds.mul (a : G.Holds x) (b : G.Holds y)
    (hx : A.Z x) (hy : A.Z y) (lx : 0 ≤ x) (ly : 0 ≤ y) :
    G.Holds (x*y) := by
  have f := a.1.mul b.1 ly
  obtain ⟨k,hk,lk,mk,e⟩ := f.slack (mul_nonneg lx ly)
  refine ⟨f,(a.2.sum b.2).near mk ?_⟩
  intro i hi
  obtain ⟨r,s,hr,hs,h⟩ := A.locate_mul hx hy hi hk lk (e i hi)
  exact ⟨r+s,⟨r,s,hr,hs,rfl⟩,h⟩

theorem Holds.shift (a : G.Holds x) (hx : 0 ≤ x) (hj : A.Z j) (lj : 0 ≤ j) :
    G.Holds (A.part x j) := by
  have p := A.pge hj lj
  have g : A.part x j ≤ x :=
    (A.floor_le _).trans ((div_le_iff₀ (A.ppos _)).mpr (le_mul_of_one_le_right hx p))
  refine ⟨a.1.mono g,((Allowed.point (G := G) 0).union (a.2.translate (-j))).near G.short ?_⟩
  intro i hi
  rcases A.locate_shift hj lj (x := x) hi with h|⟨u,hu,v⟩
  · exact ⟨0,Or.inl rfl,abs_le.mpr ⟨by linarith,by linarith [hi.2.1]⟩⟩
  · refine ⟨u-j,Or.inr (by rw [sub_neg_eq_add,sub_add_cancel]; exact hu),?_⟩
    rwa [show u-j-i=u-(i+j) by ring]

theorem Holds.pure (G : Grid A) (ht : A.Z t) (hm : Modest G.n t) (lt : 0 ≤ t) :
    G.Holds (A.P t) := by
  have f : G.Fits (A.P t) :=
    ⟨t+1,A.add ht A.one,by linarith,hm.add ((Modest.base _).mono G.one_n),
      A.pstrict ht (A.add ht A.one) (by linarith)⟩
  refine ⟨f,((Allowed.point (G := G) 0).union (Allowed.point t)).near G.short ?_⟩
  intro i hi
  obtain ⟨m,l,rfl|v⟩ := hi
  · exact ⟨0,Or.inl rfl,by rw [sub_self,abs_zero]; linarith⟩
  refine ⟨t,Or.inr rfl,?_⟩
  have a := (A.order m ht).mp (v.trans (by
    simpa only [abs_of_pos (A.ppos t)] using A.zero_dist (A.P t) (i+2)))
  have b : t < i+2 := by
    apply lt_of_not_ge
    intro bad
    have g := A.pint (A.sub ht (A.add m A.two)) (by linarith)
    have q := A.dpow g (i+2)
    rw [←A.padd (A.sub ht (A.add m A.two)) (A.add m A.two),sub_add_cancel] at q
    exact (not_le.mpr (A.ppos i)) (q ▸ v)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Rank.Grid
