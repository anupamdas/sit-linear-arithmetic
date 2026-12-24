import Rank.Run

/-!
# Reading the block endpoints of a possibly nonstandard word

A partition is expressed by numerical cuts. No list, internal or
external, is needed. The only maximum used is that of the sizes of the
blocks strictly shorter than the threshold.
-/

namespace Rank
open SIT SIT.FragBuss SIT.Sharp
variable {K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {A : Binary K} {G : Grid A} {P : List Fm} {R : Ops D}
  {N u a b x y : K} {V : Face A R}

structure Partition (A : Binary K) where
  total : K
  cut : K → Prop
  seg : K → K → K → Prop
  left : cut 0
  right : cut total
  pos : 0 < total
  valid : ∀ i, cut i → A.Z i ∧ 0 ≤ i ∧ i ≤ total
  ends : ∀ i j z, seg i j z → cut i ∧ cut j ∧ i < j
  covers : ∀ a b i, cut a → cut b → A.Z i → a ≤ i → i < b →
    ∃ s t z, seg s t z ∧ a ≤ s ∧ t ≤ b ∧ s ≤ i ∧ i < t

/-- A record only of numerical facts used by the exclusion argument.
The quantified trail is needed just at unlimited depths. -/
structure Fields (A : Binary K) (dict page m z : K) : Prop where
  fields : ∃ l h w r f g,
    Dimensions A m l h w ∧ Page A m l r ∧ Pages A page f m l r ∧
    (Unlimited h → ∃ T : Trail A, ∃ n t, T.h = h ∧
      Row A dict g T.final w T.h ∧ Last T z n t)

structure Reading (V : Face A R) (Q : Partition A) where
  mask : D
  dict : D
  page : D
  isolated : ∀ i j z, Q.seg i j z →
    ∃ k, V.val k+1 = j ∧ Bit R mask k ∧ ¬Bit R mask (R.succ k)
  data : ∀ i j z, Q.seg i j z → Fields A (V.val dict) (V.val page) (j-i) z

variable {Q : Partition A}

structure Present (G : Grid A) (r : Reading V Q) : Prop where
  fit : Modest G.n Q.total
  edits : V.present G r.mask
  keys : V.present G r.dict
  pages : V.present G r.page

def Exports (Q : Partition A) (N : K) (P : List Fm) :=
  ∀ i j z, Q.seg i j z → N ≤ j-i → ∃ c ∈ P, z = ((SIT.Words.code c):K)

def LongEnough (Q : Partition A) (N X : K) :=
  ∀ i j z, Q.seg i j z → N ≤ j-i → X < 2*(j-i)

def Ceiling (Q : Partition A) (N d : K) :=
  (d = 0 ∨ ∃ i j z, Q.seg i j z ∧ j-i < N ∧ d = j-i) ∧
    ∀ i j z, Q.seg i j z → j-i < N → j-i ≤ d

def OnlyShort (Q : Partition A) (N a b : K) :=
  ∀ i j z, Q.seg i j z → a ≤ i → j ≤ b → j-i < N

namespace Present
variable {w : Reading V Q} {i j z d : K} (r : Present G w) (L : Atlas G P)
  (q : Threshold G N u)

include r in
theorem restrict (e : Q.seg i j z) : Modest G.n (j-i) := by
  obtain ⟨g,f,_⟩ := Q.ends i j z e
  exact r.fit.mono (by linarith [(Q.valid i g).2.1,(Q.valid j f).2.2])

include L q r in
theorem heavy (e : Q.seg i j z) (t : N ≤ j-i) :
    G.n < 2*(j-i) ∧ ∃ c ∈ P, z = ((SIT.Words.code c):K) := by
  obtain ⟨l,h,w',_,_,_,dim,_,_,p⟩ := (w.data _ _ _ e).fields
  obtain ⟨T,_,_,rfl,f,g⟩ := p (dim.deep q t L.huge)
  exact Face.long_export L (dim.long q t (r.restrict e)) r.keys f g

include L q r in
theorem long : Exports Q N P ∧ LongEnough Q N G.n :=
  ⟨fun _ _ _ e t => (r.heavy L q e t).2,fun _ _ _ e t => (r.heavy L q e t).1⟩

include L q r in
theorem maximum (c : Ceiling Q N d) : 0 ≤ d ∧ Modest G.L d := by
  rcases c.1 with e|⟨i,j,z,s,t,e⟩
  · exact e.symm ▸ ⟨le_rfl,Modest.zero _⟩
  rw [e]
  obtain ⟨_,_,_,_,_,_,_,p,g,_⟩ := (w.data _ _ _ s).fields
  exact ⟨sub_nonneg.mpr (Q.ends _ _ _ s).2.2.le,Face.page_small L q t
    (r.restrict s) r.pages p g⟩

theorem upcoming (w : Reading V Q) (c : Ceiling Q N d) (f : Q.cut a) (g : Q.cut b)
    (run : OnlyShort Q N a b) : V.Upcoming w.mask a (b-a) d := by
  intro i z p e
  obtain ⟨s,t,y,m,r,v,u,h⟩ := Q.covers a b (a+i) f g
    (A.add (Q.valid a f).1 z) (by linarith) (by linarith)
  obtain ⟨k,k1,k2,k3⟩ := w.isolated _ _ _ m
  exact ⟨k,k2,k3,by linarith,by linarith [c.2 _ _ _ m (run _ _ _ m r v)]⟩

include L q r in
theorem run (c : Ceiling Q N d) (f : Q.cut a) (g : Q.cut b)
    (h : OnlyShort Q N a b) : Modest G.L (b-a) := by
  rcases le_or_gt b a with e|e
  · exact (Modest.zero _).mono (sub_nonpos.mpr e)
  have t := Face.mask_net (upcoming w c f g h)
    (A.sub (Q.valid b g).1 (Q.valid a f).1) (sub_pos.mpr e)
  obtain ⟨u,v⟩ := r.maximum L q c
  exact Face.short_run L q r.edits t (v.add G.short) (by linarith)

end Present
end Rank

