import Blocks.Network

/-!
# Tapes for the rooted verification

The two one-bit masks designate ends and ends of application vertices.
The parser tapes are needed only for independent lemma vertices. An
application has a zero-filled parser segment and uses literal equality
with its premises. All tapes concatenate without changing their data.
-/

namespace Blocks.Graph
open SIT SIT.Form SIT.Words SIT.Replay Blocks.Stream Blocks.Search

def size (vs : List Vertex) := len (chunks vs)
def space (v : Vertex) := span v.seg

def appMask (v : Vertex) := if v.link then endMask v.seg else 0

def atLemma (enc : Chunk → Nat) (v : Vertex) := if v.link then 0 else enc v.seg

structure TapeSet where
  ends : Nat
  apps : Nat
  dict : Nat
  group : Nat
  page : Nat
  deriving DecidableEq

def vertexTape (v : Vertex) : TapeSet :=
  ⟨endMask v.seg,appMask v,atLemma (fun s => (data s).d) v,
   atLemma (fun s => (data s).g) v,atLemma (fun s => (data s).p) v⟩

def zeroTape : TapeSet := ⟨0,0,0,0,0⟩

def splice (n : Nat) (u t : TapeSet) : TapeSet :=
  ⟨push n u.ends t.ends,push n u.apps t.apps,push (32*n) u.dict t.dict,
   push (32*n) u.group t.group,push (32*n) u.page t.page⟩

def bounded (n : Nat) (u : TapeSet) :=
  u.ends < 2^n ∧ u.apps < 2^n ∧ u.dict < 2^(32*n) ∧
    u.group < 2^(32*n) ∧ u.page < 2^(32*n)

def emit : List Vertex → TapeSet
  | [] => zeroTape
  | v::vs => splice (space v) (vertexTape v) (emit vs)

def slice (t : TapeSet) (i n : Nat) : TapeSet :=
  ⟨Tape.read t.ends i n,Tape.read t.apps i n,Tape.read t.dict (32*i) (32*n),
    Tape.read t.group (32*i) (32*n),Tape.read t.page (32*i) (32*n)⟩

variable {vs ws pre post : List Vertex} {a b v : Vertex}
  {u t r : TapeSet} {i m n x y z : Nat}

@[simp] theorem size_nil : size [] = 0 := rfl

@[simp] theorem size_cons (v : Vertex) (vs : List Vertex) :
    size (v::vs) = space v + size vs := len_cons _ _

theorem size_cat (vs ws : List Vertex) : size (vs ++ ws) = size vs + size ws := by
  rw [size,chunks_cat,len_append]; rfl

theorem vertex_bounded (v : Vertex) : bounded (space v) (vertexTape v) := by
  have h : endMask v.seg < 2^(space v) := by
    simpa only [space,Nat.one_mul] using end_sized v.seg
  cases e : v.link with
  | true =>
    simp only [vertexTape,appMask,atLemma,e,if_true]
    exact ⟨h,h,Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  | false =>
    simp only [vertexTape,appMask,atLemma,e,Bool.false_eq_true,if_false]
    exact ⟨h,Nat.two_pow_pos _,d_sized _,g_sized _,p_sized _⟩

theorem splice_bounded (hu : bounded m u) (ht : bounded n t) :
    bounded (m+n) (splice m u t) := by
  obtain ⟨a,b,c,d,e⟩ := hu
  obtain ⟨f,g,h,i,j⟩ := ht
  unfold bounded
  rw [Nat.mul_add]
  exact ⟨push_lt a f,push_lt b g,push_lt c h,push_lt d i,push_lt e j⟩

theorem emit_bounded (vs : List Vertex) : bounded (size vs) (emit vs) := by
  induction vs with
  | nil => exact ⟨Nat.two_pow_pos _,Nat.two_pow_pos _,Nat.two_pow_pos _,
                  Nat.two_pow_pos _,Nat.two_pow_pos _⟩
  | cons v vs ih =>
    rw [size_cons,emit]
    exact splice_bounded (vertex_bounded _) ih

theorem push_assoc (m n x y z : Nat) :
    push m x (push n y z) = push (m+n) (push m x y) z := by
  simp only [push,Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem splice_assoc (m n : Nat) (u t r : TapeSet) :
    splice m u (splice n t r) = splice (m+n) (splice m u t) r := by
  simp only [splice,push_assoc,Nat.mul_add]

theorem emit_cat (vs ws : List Vertex) :
    emit (vs ++ ws) = splice (size vs) (emit vs) (emit ws) := by
  induction vs with
  | nil => simp [splice,emit,zeroTape,push]
  | cons v vs ih =>
    rw [List.cons_append,emit,ih,splice_assoc,size_cons,emit]

theorem emit_one (v : Vertex) : emit [v] = vertexTape v := by
  simp [emit,splice,zeroTape,push]

theorem read_middle (hx : x < 2^m) (hy : y < 2^n) (z : Nat) :
    Tape.read (push m x (push n y z)) m n = y := by
  rw [Tape.read,Nat.shiftRight_eq_div_pow]
  change left _ (rest _ (push _ _ _)) = _
  rw [more hx,first hy]

theorem slice_mid (hu : bounded m u) (ht : bounded n t) (r : TapeSet) :
    slice (splice m u (splice n t r)) m n = t := by
  obtain ⟨a,b,c,d,e⟩ := hu
  obtain ⟨f,g,h,i,j⟩ := ht
  simp only [slice,splice,read_middle a f,read_middle b g,read_middle c h,
    read_middle d i,read_middle e j]

theorem slice_emit (pre : List Vertex) (v : Vertex) (post : List Vertex) :
    slice (emit (pre ++ v::post)) (size pre) (space v) = vertexTape v := by
  rw [emit_cat,emit,slice_mid (emit_bounded pre) (vertex_bounded v)]

def LocalTape (u : TapeSet) (v : Vertex) :=
  u.ends = endMask v.seg ∧ u.apps = appMask v ∧
    if v.link then u.dict = 0 ∧ u.group = 0 ∧ u.page = 0
    else Rank.Correct (Rank.scan v.seg.lines) ⟨u.dict,u.group,u.page⟩

theorem local_iff : LocalTape t v ↔ t = vertexTape v := by
  cases t with
  | mk e a d g p =>
    by_cases hv : v.link = true
    · simp [LocalTape,vertexTape,atLemma,hv]
    · simp only [LocalTape,vertexTape,atLemma,hv,if_false,TapeSet.mk.injEq]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      constructor
      · intro hc
        exact Rank.Tables.mk.inj hc.unique
      · rintro ⟨rfl,rfl,rfl⟩
        exact Rank.make _

def Accepted (vs : List Vertex) (t : TapeSet) :=
  bounded (size vs) t ∧
  ∀ pre v post, vs = pre ++ v::post →
    LocalTape (slice t (size pre) (space v)) v

theorem exists_tapes (vs : List Vertex) : Accepted vs (emit vs) := by
  refine ⟨emit_bounded _,?_⟩
  rintro pre v post rfl
  exact local_iff.mpr (slice_emit _ _ _)

theorem numeric_bound (h : Accepted vs t) :
    t.ends < proofCode (lines vs)^8 ∧ t.apps < proofCode (lines vs)^8 ∧
    t.dict < proofCode (lines vs)^8 ∧ t.group < proofCode (lines vs)^8 ∧
    t.page < proofCode (lines vs)^8 := by
  have e : 2^(32*size vs) ≤ proofCode (lines vs)^8 := sizer (chunks vs)
  have f := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : size vs ≤ 32*size vs)) e
  obtain ⟨a,b,c,d,j⟩ := h.1
  exact ⟨Nat.lt_of_lt_of_le a f,Nat.lt_of_lt_of_le b f,
    Nat.lt_of_lt_of_le c e,Nat.lt_of_lt_of_le d e,Nat.lt_of_lt_of_le j e⟩

end Blocks.Graph

