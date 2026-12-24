import Blocks.Trailing

/-!
# Suffix-rank tapes for printed lemma vertices

The splicing operation is the very same shift and addition on five
integers for every lane. The masks are shared across the four lanes.
-/
namespace Blocks.Plain
open SIT SIT.Form SIT.Replay SIT.Words Blocks.Stream Blocks.Graph

variable (c : Channel)

def localData (c : Channel) (v : Vertex) : TapeSet :=
  ⟨endMask v.seg,appMask v,atLemma (fun s => (tables c (text s)).d) v,
   atLemma (fun s => (tables c (text s)).g) v,atLemma (fun s => (tables c (text s)).p) v⟩

def output : List Vertex → TapeSet
  | [] => zeroTape
  | v::vs => splice (space v) (localData c v) (output vs)

def usable (t : TapeSet) (v : Vertex) :=
  t.ends = endMask v.seg ∧ t.apps = appMask v ∧
    if v.link then t.dict = 0 ∧ t.group = 0 ∧ t.page = 0
    else Test c (text v.seg) ⟨t.dict,t.group,t.page⟩

def Pass (vs : List Vertex) (t : TapeSet) :=
  bounded (size vs) t ∧
  ∀ pre v post, vs = pre ++ v::post →
    usable c (slice t (size pre) (space v)) v

variable {vs ws pre post : List Vertex} {t u : TapeSet} {v : Vertex} {x y : Nat}

theorem local_bound (v : Vertex) : bounded (space v) (localData c v) := by
  have h : endMask v.seg < 2^(space v) := by
    simpa only [space,Nat.one_mul] using end_sized v.seg
  cases e : v.link with
  | true =>
    simp only [localData,appMask,atLemma,e,if_true]
    exact ⟨h,h,Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  | false =>
    simp only [localData,appMask,atLemma,e,Bool.false_eq_true,if_false]
    obtain ⟨a,b,d⟩ := (make c (text v.seg)).bounds
    rw [text_length] at a b d
    have l := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 16*span v.seg ≤ 32*space v by unfold space; omega)
    exact ⟨h,Nat.two_pow_pos _,Nat.lt_of_lt_of_le a
      (Nat.pow_le_pow_right (by decide) (by unfold space; omega)),
      Nat.lt_of_lt_of_le b l,Nat.lt_of_lt_of_le d l⟩

theorem output_bounded (vs : List Vertex) : bounded (size vs) (output c vs) := by
  induction vs with
  | nil => exact emit_bounded []
  | cons v vs ih =>
    rw [size_cons,output]
    exact splice_bounded (local_bound c _) ih

theorem output_cat (vs ws : List Vertex) :
    output c (vs ++ ws) = splice (size vs) (output c vs) (output c ws) := by
  induction vs with
  | nil => simp [splice,output,zeroTape,Search.push]
  | cons v vs ih => rw [List.cons_append,output,ih,splice_assoc,size_cons,output]

theorem usable_iff : usable c t v ↔ t = localData c v := by
  cases t with
  | mk e a d g p =>
    by_cases hv : v.link = true
    · simp [usable,localData,atLemma,hv]
    · simp only [usable,localData,atLemma,hv,if_false,TapeSet.mk.injEq]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      constructor
      · intro hc
        exact Rank.Tables.mk.inj hc.unique
      · rintro ⟨rfl,rfl,rfl⟩
        exact make c _

theorem output_ok (vs : List Vertex) : Pass c vs (output c vs) := by
  refine ⟨output_bounded c _,?_⟩
  rintro pre v post rfl
  rw [usable_iff,output_cat,output,slice_mid (output_bounded c _) (local_bound c _)]

variable {c}

theorem Pass.unique (h : Pass c vs t) (g : Pass c vs u) : t = u := by
  have he : ∀ pre v post, vs = pre ++ v::post →
      slice t (size pre) (space v) = slice u (size pre) (space v) := by
    intro pre v post e
    exact ((usable_iff c).mp (h.2 pre v post e)).trans
      ((usable_iff c).mp (g.2 pre v post e)).symm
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

theorem Pass.append (h : Pass c vs t) (g : Pass c ws u) :
    Pass c (vs ++ ws) (splice (size vs) t u) := by
  rw [h.unique (output_ok _ _),g.unique (output_ok _ _),← output_cat]
  exact output_ok _ _

theorem singleton (c : Channel) (a : Fm) : Pass c [single a] (linkTape a) := by
  suffices linkTape a = output c [single a] by rw [this]; exact output_ok _ _
  simp [output,splice,Search.push,zeroTape,linkTape,localData,appMask,single,atLemma,endMask,
    span,Chunk.lines,proofWord,word_length]

theorem Pass.masks {k : Channel} (h : Pass c vs t) (g : Pass k vs u) :
    t.ends = u.ends ∧ t.apps = u.apps := by
  constructor
  · apply same_mask h.1.1 g.1.1
    intro pre v post e
    exact (h.2 pre v post e).1.trans (g.2 pre v post e).1.symm
  · apply same_mask h.1.2.1 g.1.2.1
    intro pre v post e
    exact (h.2 pre v post e).2.1.trans (g.2 pre v post e).2.1.symm

theorem Pass.numeric (h : Pass c vs t) :
    t.ends < proofCode (lines vs)^8 ∧ t.apps < proofCode (lines vs)^8 ∧
    t.dict < proofCode (lines vs)^8 ∧ t.group < proofCode (lines vs)^8 ∧
    t.page < proofCode (lines vs)^8 := by
  have e : 2^(32*size vs) ≤ proofCode (lines vs)^8 := sizer (chunks vs)
  have f := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : size vs ≤ 32*size vs)) e
  obtain ⟨a,b,c,d,j⟩ := h.1
  exact ⟨Nat.lt_of_lt_of_le a f,Nat.lt_of_lt_of_le b f,
    Nat.lt_of_lt_of_le c e,Nat.lt_of_lt_of_le d e,Nat.lt_of_lt_of_le j e⟩

theorem Pass.test (h : Pass c (pre ++ v::post) t) (e : v.link = false) :
    Test c (text v.seg) (localRank t pre v) := by
  have s := (h.2 pre v post rfl).2.2
  rw [e,if_neg Bool.false_ne_true] at s
  exact s

end Blocks.Plain

