import Rank.Submodel

/-! A smaller family of sparse supports. Each set of active positions is covered
by finitely many bands. Their thickness is measured on the logarithmic scale L. -/
namespace SIT.Presentation.Bands

open Rank
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {x y i j k t : K} {p q : K → Prop}

def Covered (l : K) (p : K → Prop) : Prop :=
  ∃ s : Finset K, ∀ i, p i → ∃ j ∈ s, Modest l |i-j|

def Holds (G : Grid A) (x : K) := G.Fits x ∧ Covered G.L (A.active x)

theorem covered_point (l x : K) : Covered l (fun i => i=x) := by
  classical
  refine ⟨{x},?_⟩
  rintro _ rfl
  exact ⟨_,Finset.mem_singleton_self _,by rw [sub_self,abs_zero]; exact .zero _⟩

theorem Covered.near (h : Covered k p) (e : Modest k t)
    (g : ∀ i, q i → ∃ j, p j ∧ |j-i| ≤ t) : Covered k q := by
  obtain ⟨S,u⟩ := h
  refine ⟨S,fun i hi => ?_⟩
  obtain ⟨j,hj,b⟩ := g i hi
  obtain ⟨c,m,a⟩ := u j hj
  exact ⟨c,m,(e.add a).mono ((abs_sub_le i j c).trans (add_le_add (by rw [abs_sub_comm]; exact b) le_rfl))⟩

omit [IsStrictOrderedRing K] in
theorem Covered.union (h : Covered k p) (g : Covered k q) :
    Covered k (fun i => p i ∨ q i) := by
  classical
  obtain ⟨s,u⟩ := h
  obtain ⟨t,v⟩ := g
  refine ⟨s ∪ t,?_⟩
  rintro i (a|a)
  · obtain ⟨j,hj,b⟩ := u i a
    exact ⟨j,Finset.mem_union.mpr (.inl hj),b⟩
  · obtain ⟨j,hj,b⟩ := v i a
    exact ⟨j,Finset.mem_union.mpr (.inr hj),b⟩

theorem Covered.sum (h : Covered k p) (g : Covered k q) :
    Covered k (Grid.cross p q) := by
  classical
  obtain ⟨s,u⟩ := h
  obtain ⟨t,v⟩ := g
  refine ⟨(s ×ˢ t).image (fun z => z.1+z.2),?_⟩
  rintro _ ⟨x,y,a,b,rfl⟩
  obtain ⟨i,c,w⟩ := u x a
  obtain ⟨j,d,z⟩ := v y b
  refine ⟨i+j,Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨c,d⟩,rfl⟩,(w.add z).mono ?_⟩
  rw [show x+y-(i+j)=(x-i)+(y-j) by ring]
  exact abs_add_le ..

omit [IsStrictOrderedRing K] in
theorem Covered.translate (h : Covered k p) (a : K) :
    Covered k (fun i => p (i-a)) := by
  classical
  obtain ⟨s,u⟩ := h
  refine ⟨s.image (· + a),fun i hi => ?_⟩
  obtain ⟨j,w,z⟩ := u _ hi
  exact ⟨_,Finset.mem_image.mpr ⟨j,w,rfl⟩,by rwa [show i-(j+a)=i-a-j by ring]⟩

theorem holds_small (h : Modest G.n x) (hx : 0 ≤ x) : Holds G x := by
  obtain ⟨t,ht,lt,g,e⟩ := G.small_bound h
  refine ⟨(G.holds_small h hx).1, (covered_point G.L 0).near g ?_⟩
  intro i hi
  refine ⟨0,rfl,?_⟩
  rw [zero_sub,abs_neg,abs_of_nonneg hi.2.1]
  rcases A.active_below ht hx e hi with v|v <;> linarith
theorem Holds.add (a : Holds G x) (b : Holds G y) : Holds G (x+y) :=
  ⟨a.1.add b.1,(a.2.union b.2).near G.short (fun _ h => A.locate_add h)⟩

theorem Holds.sub (a : Holds G x) (b : Holds G y) (ly : 0 ≤ y) : Holds G (x-y) :=
  ⟨a.1.mono (by linarith),(a.2.union b.2).near G.short (fun _ h => A.locate_sub h)⟩

theorem Holds.mul (a : Holds G x) (b : Holds G y)
    (hx : A.Z x) (hy : A.Z y) (lx : 0 ≤ x) (ly : 0 ≤ y) :
    Holds G (x*y) := by
  have f := a.1.mul b.1 ly
  obtain ⟨k,hk,lk,mk,e⟩ := f.slack (mul_nonneg lx ly)
  refine ⟨f,(a.2.sum b.2).near mk ?_⟩
  intro i hi
  obtain ⟨r,s,hr,hs,h⟩ := A.locate_mul hx hy hi hk lk (e i hi)
  exact ⟨r+s,⟨r,s,hr,hs,rfl⟩,h⟩

theorem Holds.shift (a : Holds G x) (hx : 0 ≤ x) (hj : A.Z j) (lj : 0 ≤ j) :
    Holds G (A.part x j) := by
  have p := A.pge hj lj
  have g : A.part x j ≤ x :=
    (A.floor_le _).trans ((div_le_iff₀ (A.ppos _)).mpr (le_mul_of_one_le_right hx p))
  refine ⟨a.1.mono g,((covered_point G.L 0).union (a.2.translate (-j))).near G.short ?_⟩
  intro i hi
  rcases A.locate_shift hj lj (x := x) hi with h|⟨u,hu,v⟩
  · exact ⟨0,Or.inl rfl,abs_le.mpr ⟨by linarith,by linarith [hi.2.1]⟩⟩
  · refine ⟨u-j,Or.inr (by rw [sub_neg_eq_add,sub_add_cancel]; exact hu),?_⟩
    rwa [show u-j-i=u-(i+j) by ring]

theorem Holds.pure (G : Grid A) (ht : A.Z t) (hm : Modest G.n t) (lt : 0 ≤ t) :
    Holds G (A.P t) := by
  have f : G.Fits (A.P t) :=
    ⟨t+1,A.add ht A.one,by linarith,hm.add ((Modest.base _).mono G.one_n),
      A.pstrict ht (A.add ht A.one) (by linarith)⟩
  refine ⟨f,((covered_point G.L 0).union (covered_point G.L t)).near G.short ?_⟩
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

end SIT.Presentation.Bands

