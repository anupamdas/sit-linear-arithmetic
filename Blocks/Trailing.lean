import Blocks.Grid

/-!
# Reading the export from the last reversed piece

The first digit of this piece is a real separator. A second separator
in a shared prefix cannot be a padding tick. Nothing in these lemmas
requires the competing claim to have a bounded standard length.
-/
namespace Blocks.Plain
open SIT SIT.Form SIT.Words Blocks.Rank Blocks.Search
open Blocks.Stream (span span_ge)

def sep : Digit := toDigit .sep

def tag (a : Fm) := (sep :: (digits (word a)).reverse) ++ [sep]

def width (s : Chunk) := size (text s)
def finalAt (s : Chunk) := aligned (width s) (span s - 1)
def ending (s : Chunk) := chunk (text s) (width s) (finalAt s)
def lastKey (s : Chunk) := key (ending s)

variable {s : Chunk} {p q v x : List Digit} {d h i : Nat} {a b : Fm}

theorem width_eq (s : Chunk) : width s = piece (bits (span s)) := by
  rw [width,size,text_length]

theorem width_pos (s : Chunk) : 0 < width s := size_pos _

theorem final_location (s : Chunk) :
    width s ∣ finalAt s ∧ finalAt s < span s ∧ span s ≤ finalAt s + width s := by
  have := span_ge s
  exact ⟨aligned_dvd ..,Nat.lt_of_le_of_lt (aligned_le ..) (by omega),
    by have := aligned_lt (width_pos s) (span s-1); unfold finalAt; omega⟩

theorem part (s : Chunk) : ending s ∈ parts (text s) (width s) :=
  mem_parts.mpr ⟨_,by rw [text_length]; exact (final_location s).2.1,
    Nat.mod_eq_zero_of_dvd (final_location s).1,rfl⟩

theorem last_length (s : Chunk) : (ending s).length = width s := part_length (part s)

theorem last_lower (s : Chunk) : span s < (lastKey s)^16 := by
  rw [← text_length s]
  exact key_lo (last_length s)

theorem last_upper (hh : 1 < width s) : (lastKey s)^16 ≤ 2^21*(span s)^5 := by
  rw [← text_length s]
  exact key_hi hh (last_length s)

theorem tag_length (a : Fm) : (tag a).length = a.len+2 := by simp [tag,dig_len]

theorem tag_eq (x : List Digit) : readExport (tag a ++ x) = digits (word a) :=
  read_head a x

theorem prefix_unique (e : List.IsPrefix (tag a) x) (g : List.IsPrefix (tag b) x) : a = b := by
  obtain ⟨v,u⟩ := e
  obtain ⟨w,t⟩ := g
  have z := congrArg readExport (u.trans t.symm)
  rw [tag_eq,tag_eq] at z
  exact word_inj (digits_inj z)

theorem rear (s : Chunk) :
    (text s).reverse = sep :: ((digits (word s.claim)).reverse ++
      (digits (proofWord s.body)).reverse) := by
  rw [text,Chunk.lines,proofWord_append,dig_append,List.reverse_append,
    proofWord,dig_append,proofWord,List.reverse_append]
  rfl

theorem lead (p : List Fm) : (digits (proofWord p)).reverse = [] ∨
    ∃ t, (digits (proofWord p)).reverse = sep :: t := by
  cases e : p.reverse with
  | nil =>
    left
    have pe : p = [] := by simpa using congrArg List.reverse e
    rw [pe]; rfl
  | cons a l =>
    have eq : p = l.reverse ++ [a] := by simpa using congrArg List.reverse e
    right
    rw [eq]
    exact ⟨_,rear ⟨l.reverse,a⟩⟩

theorem actual_tag (s : Chunk) :
    List.IsPrefix (tag s.claim) ((text s).reverse ++ [sep]) := by
  rw [rear,tag]
  rcases lead s.body with h|⟨v,h⟩
  · simp [h]
  · exact ⟨v ++ [sep],by simp [h]⟩

theorem last_slab (s : Chunk) :
    slab (text s) (width s) (finalAt s) =
      (text s).reverse.take (span s-finalAt s) := by
  have h := (final_location s).2.2
  rw [slab,List.take_of_length_le (by rw [List.length_drop,text_length]; omega),
    List.reverse_drop,text_length]

theorem first_separator (s : Chunk) : (ending s)[0]? = some sep := by
  have z := width_pos s
  have d := (final_location s).2.1
  rw [ending,chunk,List.getElem?_take_of_lt z,last_slab,
    List.getElem?_append_left (by rw [List.length_take,List.length_reverse,text_length]; omega),
    List.getElem?_take_of_lt (by omega),rear]
  rfl

theorem remove_ticks (e : List.IsPrefix (p ++ [sep]) (q ++ List.replicate h tick)) :
    List.IsPrefix (p ++ [sep]) q := by
  have le : (p ++ [sep]).length ≤ q.length := by
    rw [List.length_append,List.length_singleton]
    apply Nat.le_of_not_gt
    intro hn
    have g : (q ++ List.replicate h tick)[p.length]? = some sep := by
      obtain ⟨r,eq⟩ := e
      rw [← eq,List.getElem?_append_left (by simp),List.getElem?_concat_length]
    rw [List.getElem?_append_right (by omega),List.getElem?_replicate] at g
    split at g
    · exact (by decide : some tick ≠ some sep) g
    · contradiction
  rw [List.prefix_iff_eq_take] at e ⊢
  rwa [List.take_append_of_le_length le] at e

theorem export_eq (e : List.IsPrefix (tag a) (ending s)) : a = s.claim := by
  have g := remove_ticks (List.prefix_take_iff.mp e).1
  rw [last_slab] at g
  exact prefix_unique ((g.trans (List.take_prefix ..)).trans (List.prefix_append _ _)) (actual_tag s)

theorem tag_covered (e : List.IsPrefix (tag s.claim) (text s).reverse)
    (h : s.claim.len+2 ≤ span s-finalAt s) :
    List.IsPrefix (tag s.claim) (ending s) := by
  have z := (final_location s).2.2
  apply List.prefix_take_iff.mpr
  refine ⟨?_,by rw [tag_length]; omega⟩
  rw [last_slab]
  exact (List.prefix_take_iff.mpr ⟨e,by rwa [tag_length]⟩).trans (List.prefix_append _ _)

theorem tag_full (h : s.claim.len+2 ≤ span s-finalAt s) :
    List.IsPrefix (tag s.claim) (ending s) := by
  apply tag_covered _ h
  have e := actual_tag s
  rw [List.prefix_iff_eq_take] at e ⊢
  rwa [List.take_append_of_le_length (by rw [List.length_reverse,text_length,tag_length]; omega)] at e

theorem last_positive (h : 0 < i) : 0 < front .line (ending s) i := by
  have one : front .line (ending s) 1 = 1 := by
    have hl : 0 < (ending s).length := by rw [last_length]; exact width_pos _
    obtain ⟨_,hd⟩ := List.getElem?_eq_some_iff.mp (first_separator s)
    rw [front_step .line hl,hd]
    rfl
  exact Nat.le_trans (Nat.le_of_eq one.symm) (front_mono .line _ h)

theorem page_positive (hi : i < (text s).length) : 0 < back .line (text s) i := by
  have h : (text s).drop i = ((digits (proofWord s.body) ++ digits (word s.claim)).drop i) ++ [sep] := by
    have eq : text s = (digits (proofWord s.body) ++ digits (word s.claim)) ++ [sep] := by
      rw [text,Chunk.lines,proofWord_append,dig_append,proofWord,dig_append,
        proofWord,← List.append_assoc]; rfl
    rw [eq] at hi ⊢
    rw [List.drop_append_of_le_length (by simp only [List.length_append,List.length_singleton] at hi ⊢; omega)]
  rw [back,h,freq_append]
  exact Nat.succ_pos _

end Blocks.Plain

