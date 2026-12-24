import Blocks.Streams

/-!
# Consequences of any valid layout

These are necessary bit changes in the actual global masks and parser
tapes. No assumption about how the witness was obtained is used.
-/
namespace Blocks.Stream
open SIT Blocks.Rank Blocks.Search

variable {ss pre post : List Chunk} {s : Chunk} {u : Witness} {x i k w j : Nat}

theorem read_flip (h : Tape.flip (Tape.read x i w) j) (hj : j+1 < w) :
    Tape.flip x (i+j) := by
  unfold Tape.flip at *
  rw [Tape.bit_read _ _ (by omega : j < w),Tape.bit_read _ _ hj,← Nat.add_assoc] at h
  exact h

theorem mask_flip (h : u.Valid (pre ++ s::post)) :
    Tape.flip u.m (len pre + (span s - 2)) := by
  obtain ⟨he,_⟩ := h.2.2.2.2 pre s post rfl
  have b := span_ge s
  apply read_flip (w := span s) _ (by omega)
  rw [he,Tape.flip,endMask,Nat.testBit_two_pow,Nat.testBit_two_pow]
  rw [decide_eq_true (show span s-1 = span s-2+1 by omega),
    decide_eq_false (show ¬span s-1 = span s-2 by omega)]
  decide

def localTapes (u : Witness) (pre : List Chunk) (s : Chunk) : Tables :=
  ⟨Tape.read u.d (32*len pre) (32*span s), Tape.read u.g (32*len pre) (32*span s),
    Tape.read u.p (32*len pre) (32*span s)⟩

theorem valid_part (h : u.Valid (pre ++ s::post)) :
    Rank.Correct (scan s.lines) (localTapes u pre s) :=
  (h.2.2.2.2 pre s post rfl).2

theorem page_obligation (h : u.Valid (pre ++ s::post))
    (hi : i < (scan s.lines).length) (hd : R (scan s.lines) ∣ i) :
    ∃ j < bits (scan s.lines).length + 2, Tape.flip u.p (32*len pre + (8*i+j)) := by
  have z := valid_part h
  obtain ⟨j,hj,hf⟩ := page_flips z.dict z.glaw z.plaw hi hd
  refine ⟨j,hj,read_flip (w := 32*span s) hf ?_⟩
  have g := bits_le (scan s.lines).length
  have v : (scan s.lines).length = span s+1 := scan_length _
  have := span_ge s
  omega

theorem first_piece (s : Chunk) :
    window (scan s.lines) (size (scan s.lines)) 0 ∈
      pieces (scan s.lines) (size (scan s.lines)) :=
  mem_pieces.mpr ⟨0,by rw [scan_length]; omega, Nat.zero_mod _,rfl⟩

abbrev depth (s : Chunk) := size (scan s.lines)
abbrev window0 (s : Chunk) := window (scan s.lines) (depth s) 0
def key0 (s : Chunk) := key (window0 s)

theorem key_lower (s : Chunk) : span s+1 < (key0 s)^16 := by
  have h := key_lo (n := (scan s.lines).length) (plen (first_piece s))
  rwa [scan_length] at h

theorem key_upper (hh : 1 < depth s) : (key0 s)^16 ≤ 2^21*(span s+1)^5 := by
  have h := key_hi (n := (scan s.lines).length) hh (plen (first_piece s))
  rwa [scan_length] at h

theorem row_obligation (h : u.Valid (pre ++ s::post)) (hh : 1 < depth s)
    (hi : i ≤ depth s) :
    ∃ j < bits (3*depth s+1), Tape.flip u.d
      (32*len pre + (addr (depth s) (key0 s) i + j)) := by
  obtain ⟨j,hj,hf⟩ := row_flips (valid_part h).dict hh (first_piece s) hi
  refine ⟨j,hj,read_flip (w := 32*span s) hf ?_⟩
  change j < bits (3*depth s+1) at hj
  have he := cap (n := (scan s.lines).length) hh (plen (first_piece s))
    (j := i) (by rw [plen (first_piece s)]; exact hi)
  rw [plen (first_piece s)] at he
  change addr (depth s) (key0 s) i + (bits (3*depth s+1)+1) ≤ (scan s.lines).length at he
  have v : (scan s.lines).length = span s+1 := scan_length _
  have := span_ge s
  omega

/-- If the initial seed of a competing block occurs in one of the
positive sources, that block exports the corresponding claim. -/
theorem identify {p : Chunk} {P : List Fm} {x : List Digit} (hp : p.claim ∈ P)
    (hk : p.claim.len+2 ≤ k) (hl : k ≤ depth s)
    (h1 : k ≤ span p+1) (h2 : k ≤ span s+1)
    (hm : x ∈ pieces (scan p.lines) (depth s))
    (he : x.take k = (window0 s).take k) : s.claim ∈ P := by
  apply seed_rigid (p := p.body) (q := s.body) hp hk hl _ _ hm he
  · rw [scan_length]; exact h1
  · rw [scan_length]; exact h2

end Blocks.Stream

