import Blocks.Price

/-!
# Ordinary segments, with all lines parsed

No graph condition is required. Each segment may use prior conclusions.
A single mask suffices, since there are no unparsed applications.
Distribution already follows on supplying a standalone parse of the
conclusion. All single standard lines have such parses.
-/
namespace Blocks.Plain.Segments
open SIT SIT.Form SIT.Words SIT.Replay Blocks.Graph Blocks.Search

def vertices (ss : List Chunk) := ss.map (fun s => Vertex.mk s false)
def endingOf (a : Fm) : Tapes := recordOf [unit [] a]

variable {C : Calculus Fm Nat} {x y : Nat} {ss tt : List Chunk}
  {s : Chunk} {t u : Tapes} {a b : Fm} {p q : List Fm}

theorem chunks_eq (ss : List Chunk) : chunks (vertices ss) = ss := by
  simp [chunks,vertices,Function.comp_def]

theorem size_eq (ss : List Chunk) : size (vertices ss) = (proofWord (flatten ss)).length := by
  rw [size,chunks_eq]; rfl

theorem cat (ss tt : List Chunk) : vertices (ss ++ tt) = vertices ss ++ vertices tt :=
  List.map_append

theorem all_parsed (v : Vertex) (h : v ∈ vertices ss) : v.link = false := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem blank : (output .line (vertices ss)).apps = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change (splice _ (localData .line ⟨s,false⟩) (output .line (vertices ss))).apps = _
    simp [splice,localData,appMask,ih,push]

def Valid (C : Calculus Fm Nat) (p : List Fm) (a : Fm) (t : Tapes) :=
  ∃ ss s, Good C (ss ++ [s]) ∧ s.claim = a ∧ flatten (ss ++ [s]) = p ∧
    Stored (vertices (ss ++ [s])) t

theorem Valid.bound (h : Valid C p a t) (c : Channel) :
    (t c).ends < proofCode p ^ 8 ∧ (t c).apps = 0 ∧
    (t c).dict < proofCode p ^ 8 ∧ (t c).group < proofCode p ^ 8 ∧
    (t c).page < proofCode p ^ 8 := by
  obtain ⟨_,_,_,_,rfl,g⟩ := h
  have d := (g c).numeric
  rw [lines,chunks_eq] at d
  refine ⟨d.1,?_,d.2.2⟩
  rw [((g c).masks (g .line)).2,g.unique]
  exact blank

theorem Valid.mp (hc : Formats C) (h : Valid C p (imp a b) t) (k : Valid C q a u) :
    Valid C (p ++ q ++ [b]) b
      (joins (length p+length q) (joins (length p) t u) (endingOf b)) := by
  obtain ⟨ss,s,h,e,rfl,ht⟩ := h
  obtain ⟨tt,z,k,rfl,rfl,hu⟩ := k
  have step : Step C (exports ((ss ++ [s]) ++ (tt ++ [z]))) b := by
    apply Join.step _ hc
    exact .mp (a := z.claim) (by simp only [exports_append,exports_one]; simp [e]) (by simp only [exports_append,exports_one]; simp)
  refine ⟨_,_,(h.concat k).last step,rfl,by simp only [flatten_append,flatten_one]; rfl,?_⟩
  rw [cat,cat]
  have hh := (ht.append hu).append (stored [unit [] b])
  rw [size_cat,size_eq,size_eq] at hh
  exact hh

theorem Valid.gen (hc : Formats C) (h : Valid C p a t) (i : Nat) :
    Valid C (p ++ [all i a]) (all i a) (joins (length p) t (endingOf (all i a))) := by
  obtain ⟨ss,s,h,rfl,rfl,ht⟩ := h
  have step : Step C (exports (ss ++ [s])) (all i s.claim) :=
    (Join.gen i (by simp)).step hc
  refine ⟨_,_,h.last step,rfl,by simp only [flatten_append,flatten_one]; rfl,?_⟩
  rw [cat]
  have hh := ht.append (stored [unit [] (all i s.claim)])
  rw [size_eq] at hh
  exact hh

def Certified (C : Calculus Fm Nat) (x y : Nat) :=
  ∃ p a t, proofCode p = x ∧ code a = y ∧ Valid C p a t

theorem valid_iff : (∃ t, Valid C p a t) ↔ Checks C p a := by
  constructor
  · rintro ⟨t,ss,s,h,e,rfl,_⟩
    exact ⟨ss,s,h,e,rfl⟩
  · rintro ⟨ss,s,h,e,rfl⟩
    exact ⟨_,ss,s,h,e,rfl,stored _⟩

theorem certified_iff (hc : Formats C) : Certified C x y ↔ Plain.Certified C x y := by
  constructor
  · rintro ⟨p,f,t,hx,hy,ht⟩
    obtain ⟨u,hu⟩ := (Plain.valid_iff hc).mpr (valid_iff.mp ⟨t,ht⟩)
    exact ⟨p,f,u,hx,hy,hu⟩
  · rintro ⟨p,f,t,hx,hy,ht⟩
    obtain ⟨u,hu⟩ := valid_iff.mpr ((Plain.valid_iff hc).mp ⟨t,ht⟩)
    exact ⟨p,f,u,hx,hy,hu⟩

theorem certified_S : Certified S x y ↔ raw x y = true :=
  (certified_iff formats_S).trans Plain.certified_S

theorem certified_T (i : Nat) : Certified (T i) x y ↔
    FragCheck.checkCode (FragPresentation.admits FragLengthGraph.lengthF i) base x y = true :=
  (certified_iff (formats_T i)).trans (Plain.certified_T i)

end Blocks.Plain.Segments

