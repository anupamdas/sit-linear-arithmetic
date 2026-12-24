import Blocks.Export
import Blocks.SCheck
import Blocks.Pack

/-!
# Layout in an ordinary proof numeral

A single bit per printed token identifies the last separators. The
three long parser tapes occupy disjoint segments indexed by printed
block starts. The virtual cons is included in each parser's allocation.
-/
namespace Blocks.Stream
open SIT SIT.Form SIT.Words SIT.Replay
open Blocks.Rank Blocks.Search

def span (s : Chunk) := (proofWord s.lines).length
def len (ss : List Chunk) := (proofWord (flatten ss)).length
def data (s : Chunk) := tables (scan s.lines)
def endMask (s : Chunk) := 2^(span s - 1)

theorem span_ge (s : Chunk) : 3 ≤ span s := by
  have := Marking.len_min s.claim
  simp only [span,Chunk.lines,proofWord_append,List.length_append,proofWord,
    word_length,List.length_cons,List.length_nil]
  omega

theorem len_append (ss tt : List Chunk) : len (ss ++ tt) = len ss + len tt := by
  rw [len,len,len,flatten_append,proofWord_append,List.length_append]

theorem len_cons (s : Chunk) (ss : List Chunk) : len (s::ss) = span s + len ss := by
  change (proofWord (s.lines ++ flatten ss)).length = _
  rw [proofWord_append,List.length_append]
  rfl

def concat (w : Nat) (enc : Chunk → Nat) : List Chunk → Nat
  | [] => 0
  | s::ss => push (w*span s) (enc s) (concat w enc ss)

variable {s : Chunk} {ss tt pre post : List Chunk} {w : Nat} {enc : Chunk → Nat}
  {x y z i j k : Nat}

def Sized (w : Nat) (enc : Chunk → Nat) :=
  ∀ s : Chunk, enc s < 2^(w*span s)

theorem end_sized : Sized 1 endMask := by
  intro s
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
  have := span_ge s
  omega

theorem tables_sized (f : Tables → Nat)
    (h : ∀ xs, f (tables xs) < 2^(16*xs.length)) :
    Sized 32 (fun s => f (data s)) := by
  intro s
  apply Nat.lt_of_lt_of_le (h _)
  apply Nat.pow_le_pow_right (by decide)
  rw [scan_length]
  have := span_ge s
  change 16*(span s+1) ≤ _
  omega

theorem d_sized : Sized 32 (fun s => (data s).d) :=
  tables_sized Tables.d (fun xs => Nat.lt_of_lt_of_le (make xs).bounds.1
    (Nat.pow_le_pow_right (by decide) (by omega)))
theorem g_sized : Sized 32 (fun s => (data s).g) :=
  tables_sized Tables.g (fun xs => (make xs).bounds.2.1)
theorem p_sized : Sized 32 (fun s => (data s).p) :=
  tables_sized Tables.p (fun xs => (make xs).bounds.2.2)

theorem concat_lt (hs : Sized w enc) (ss : List Chunk) :
    concat w enc ss < 2^(w*len ss) := by
  induction ss with
  | nil =>
    change 0 < 2^_
    exact Nat.two_pow_pos _
  | cons s ss ih =>
    rw [len_cons,Nat.mul_add]
    exact push_lt (hs _) ih

theorem concat_append (w : Nat) (enc : Chunk → Nat) (ss tt : List Chunk) :
    concat w enc (ss ++ tt) = push (w*len ss) (concat w enc ss) (concat w enc tt) := by
  induction ss with
  | nil => simp [concat,push,len,flatten,proofWord]
  | cons s ss ih =>
    rw [List.cons_append,concat,ih,len_cons,Nat.mul_add,concat,push,push,push,push,
      Nat.pow_add,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]

theorem read_block (hs : Sized w enc) (pre : List Chunk) (s : Chunk) (post : List Chunk) :
    Tape.read (concat w enc (pre ++ s::post)) (w*len pre) (w*span s) = enc s := by
  rw [Tape.read,Nat.shiftRight_eq_div_pow,concat_append]
  change left _ (rest _ (push _ _ _)) = _
  rw [more (concat_lt hs _),concat,first (hs _)]

def PartAt (m d g p : Nat) (pre : List Chunk) (s : Chunk) :=
  Tape.read m (len pre) (span s) = endMask s ∧
  Rank.Correct (scan s.lines)
    ⟨Tape.read d (32*len pre) (32*span s), Tape.read g (32*len pre) (32*span s),
      Tape.read p (32*len pre) (32*span s)⟩

structure Witness where
  m : Nat
  d : Nat
  g : Nat
  p : Nat

def Witness.Valid (t : Witness) (ss : List Chunk) :=
  t.m < 2^(len ss) ∧ t.d < 2^(32*len ss) ∧ t.g < 2^(32*len ss) ∧ t.p < 2^(32*len ss) ∧
    ∀ pre s post, ss = pre ++ s :: post → PartAt t.m t.d t.g t.p pre s

def witness (ss : List Chunk) : Witness :=
  ⟨concat 1 endMask ss,concat 32 (fun s => (data s).d) ss,
    concat 32 (fun s => (data s).g) ss,concat 32 (fun s => (data s).p) ss⟩

theorem witness_valid (ss : List Chunk) : (witness ss).Valid ss := by
  refine ⟨by simpa only [Nat.one_mul] using concat_lt end_sized ss,concat_lt d_sized _,
    concat_lt g_sized _,concat_lt p_sized _,?_⟩
  rintro pre s post rfl
  constructor
  · simpa only [Nat.one_mul] using read_block end_sized pre s post
  · simp only [witness, read_block d_sized,read_block g_sized,read_block p_sized]
    exact make _

theorem sizer (ss : List Chunk) : 2^(32*len ss) ≤ proofCode (flatten ss)^8 := by
  have lo := (pack_bounds (proofWord (flatten ss))).1
  have e := Nat.pow_le_pow_left lo 8
  change (2^(4*len ss))^8 ≤ proofCode (flatten ss)^8 at e
  rw [← Nat.pow_mul,show 4*len ss*8 = 32*len ss by omega] at e
  exact e

variable {u : Witness} {C : Calculus Fm Nat}

theorem Witness.bound (h : u.Valid ss) :
    u.m < proofCode (flatten ss)^8 ∧ u.d < proofCode (flatten ss)^8 ∧
    u.g < proofCode (flatten ss)^8 ∧ u.p < proofCode (flatten ss)^8 := by
  obtain ⟨a,b,c,d,_⟩ := h
  have m : u.m < 2^(32*len ss) :=
    Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨Nat.lt_of_lt_of_le m (sizer _),Nat.lt_of_lt_of_le b (sizer _),
    Nat.lt_of_lt_of_le c (sizer _),Nat.lt_of_lt_of_le d (sizer _)⟩

def Supports (C : Calculus Fm Nat) (x y : Nat) :=
  ∃ ss s, Good C (ss ++ [s]) ∧ proofCode (flatten (ss ++ [s])) = x ∧ code s.claim = y ∧
    ∃ u : Witness, u.Valid (ss ++ [s])

theorem supports_iff : Supports C x y ↔
    ∃ l a, proofCode l = x ∧ code a = y ∧ Checks C l a := by
  constructor
  · rintro ⟨ss,s,h,hx,hy,_⟩
    exact ⟨_,_,hx,hy,ss,s,h,rfl,rfl⟩
  · rintro ⟨_,_,hx,hy,ss,s,h,rfl,rfl⟩
    exact ⟨ss,s,h,hx,hy,_,witness_valid _⟩

theorem S_words : Supports S x y ↔ raw x y = true := supports_iff.trans raw_iff.symm

theorem T_words (i : Nat) : Supports (T i) x y ↔
    FragCheck.checkCode (FragPresentation.admits FragLengthGraph.lengthF i) base x y = true := by
  rw [supports_iff,FragCheck.checkCode_iff]
  constructor
  · rintro ⟨l,a,hx,hy,hh⟩
    obtain ⟨r,rfl,g⟩ := checks_iff.mp hh
    exact ⟨_,_,hx,hy,g⟩
  · rintro ⟨r,a,hx,hy,h⟩
    exact ⟨_,_,hx,hy,checks_iff.mpr ⟨r,rfl,h⟩⟩

end Blocks.Stream

