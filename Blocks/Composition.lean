import Blocks.Layout

/-!
# Joining the actual supplied masks and parser tapes

For a fixed segmentation each local test has a unique answer. The
concatenation theorem below works from arbitrary supplied witnesses.
No parse of the new line or reparse of the old proof is used.
-/

namespace Blocks.Graph
open SIT SIT.Form SIT.Words SIT.Replay Blocks.Stream Blocks.Search

variable {vs ws pre post : List Vertex} {a b v z : Vertex}
  {u t r : TapeSet} {i m n x y w : Nat} {C : Calculus Fm Nat}
  {p q : List Fm} {A B : Fm}

theorem cover (hi : i < w * size vs) :
    ∃ pre v post j, vs = pre ++ v::post ∧ j < w * space v ∧ i = w * size pre + j := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    rw [size_cons,Nat.mul_add] at hi
    by_cases h : i < w * space v
    · exact ⟨[],v,vs,i,rfl,h,by simp⟩
    obtain ⟨pre,z,post,j,e,hj,eq⟩ := ih (i := i-w*space v) (by omega)
    refine ⟨v::pre,z,post,j,by simp only [List.cons_append,e],hj,?_⟩
    rw [size_cons,Nat.mul_add]
    omega

theorem same_tape (hx : x < 2^(w*size vs)) (hy : y < 2^(w*size vs))
    (test : ∀ pre v post, vs = pre ++ v::post →
      Tape.read x (w*size pre) (w*space v) = Tape.read y (w*size pre) (w*space v)) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w*size vs
  · obtain ⟨pre,v,post,k,e,hk,rfl⟩ := cover hj
    rw [← Tape.bit_read _ _ hk,test _ _ _ e,Tape.bit_read _ _ hk]
  · rw [Tape.high_zero hx (Nat.le_of_not_gt hj),Tape.high_zero hy (Nat.le_of_not_gt hj)]

theorem same_mask (hx : x < 2^(size vs)) (hy : y < 2^(size vs))
    (test : ∀ pre v post, vs = pre ++ v::post →
      Tape.read x (size pre) (space v) = Tape.read y (size pre) (space v)) :
    x = y := by
  apply same_tape (w := 1) (vs := vs) (by simpa using hx) (by simpa using hy)
  simpa using test

theorem Accepted.unique (h : Accepted vs t) (g : Accepted vs u) : t = u := by
  have he : ∀ pre v post, vs = pre ++ v::post →
      slice t (size pre) (space v) = slice u (size pre) (space v) := by
    intro pre v post e
    exact (local_iff.mp (h.2 pre v post e)).trans (local_iff.mp (g.2 pre v post e)).symm
  obtain ⟨a,b,c,d,e⟩ := h.1
  obtain ⟨f,l,m,n,s⟩ := g.1
  have h1 := same_mask a f (fun _ _ _ hh => congrArg TapeSet.ends (he _ _ _ hh))
  have h2 := same_mask b l (fun _ _ _ hh => congrArg TapeSet.apps (he _ _ _ hh))
  have h3 := same_tape c m (fun _ _ _ hh => congrArg TapeSet.dict (he _ _ _ hh))
  have h4 := same_tape d n (fun _ _ _ hh => congrArg TapeSet.group (he _ _ _ hh))
  have h5 := same_tape e s (fun _ _ _ hh => congrArg TapeSet.page (he _ _ _ hh))
  cases t
  cases u
  simp_all only [TapeSet.mk.injEq,and_self]

theorem Accepted.append (h : Accepted vs t) (g : Accepted ws u) :
    Accepted (vs ++ ws) (splice (size vs) t u) := by
  rw [h.unique (exists_tapes _),g.unique (exists_tapes _),← emit_cat]
  exact exists_tapes _

def linkTape (f : Fm) : TapeSet := ⟨2^f.len,2^f.len,0,0,0⟩

theorem single_tape (f : Fm) : Accepted [single f] (linkTape f) := by
  suffices linkTape f = emit [single f] by rw [this]; exact exists_tapes _
  simp [emit_one,linkTape,vertexTape,appMask,single,atLemma,endMask,span,Chunk.lines,
    proofWord,word_length]

def Valid (C : Calculus Fm Nat) (p : List Fm) (f : Fm) (t : TapeSet) :=
  ∃ vs v, Proof C (vs ++ [v]) ∧ v.claim = f ∧ lines (vs ++ [v]) = p ∧
    Accepted (vs ++ [v]) t

def length (p : List Fm) := (proofWord p).length

theorem Valid.mp (h : Valid C p (imp A B) t) (g : Valid C q A u) :
    Valid C (p ++ q ++ [B]) B
      (splice (length p+length q) (splice (length p) t u) (linkTape B)) := by
  obtain ⟨vs,v,h,e,rfl,ht⟩ := h
  obtain ⟨ws,z,g,rfl,rfl,hu⟩ := g
  refine ⟨_,_,h.mp g e,rfl,by simp only [lines_cat,lines_one]; rfl,?_⟩
  have hh := (ht.append hu).append (single_tape B)
  rw [size_cat] at hh
  exact hh

theorem Valid.gen (h : Valid C p A t) (i : Nat) :
    Valid C (p ++ [all i A]) (all i A) (splice (length p) t (linkTape (all i A))) := by
  obtain ⟨vs,v,h,rfl,rfl,ht⟩ := h
  exact ⟨_,_,h.gen i,rfl,by rw [lines_cat,lines_one]; rfl,ht.append (single_tape _)⟩

def Certified (C : Calculus Fm Nat) (x y : Nat) :=
  ∃ p a t, proofCode p = x ∧ code a = y ∧ Valid C p a t

theorem valid_iff (hc : Formats C) : (∃ t, Valid C p A t) ↔ Checks C p A := by
  rw [← verifies_iff hc]
  constructor
  · rintro ⟨t,vs,v,h,e,rfl,_⟩
    exact ⟨vs,v,h,e,rfl⟩
  · rintro ⟨vs,v,h,e,rfl⟩
    exact ⟨_,vs,v,h,e,rfl,exists_tapes _⟩

theorem certified_iff (hc : Formats C) : Certified C x y ↔ Supports C x y := by
  rw [supports_iff]
  constructor
  · rintro ⟨p,a,t,hx,hy,h⟩
    exact ⟨p,a,hx,hy,(valid_iff hc).mp ⟨t,h⟩⟩
  · rintro ⟨p,a,hx,hy,h⟩
    obtain ⟨t,g⟩ := (valid_iff hc).mpr h
    exact ⟨p,a,t,hx,hy,g⟩

theorem certified_S : Certified S x y ↔ raw x y = true :=
  (certified_iff formats_S).trans S_words

theorem certified_T (i : Nat) : Certified (T i) x y ↔
    FragCheck.checkCode (FragPresentation.admits FragLengthGraph.lengthF i) base x y = true :=
  (certified_iff (formats_T i)).trans (T_words i)

end Blocks.Graph

