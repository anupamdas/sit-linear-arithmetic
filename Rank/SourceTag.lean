import Rank.UniformKeys

/-!
# An exporter in a source word gives a complete literal tag
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o d : m.X} {δ : Tok} {D : ℕ}


open Blocks.Rank

theorem from_tag (p : (word B).length+2 ≤ D) (q : T.d 0 = Blocks.Plain.sep)
    (b : T.d (((word B).length:K)+1) = Blocks.Plain.sep)
    (a : ∀ j : ℕ, ∀ l : j < (word B).length,
      T.d ((j:K)+1) = toDigit (word B)[(word B).length-1-j]) :
    List.IsPrefix (Blocks.Plain.tag B) (T.seed D) := by
  apply List.isPrefix_iff.mpr
  intro j l
  rw [← List.getElem?_eq_getElem l]
  rw [tag_length,← word_length] at l
  rw [T.seed_digit (l.trans_le p)]
  cases j with
  | zero => rw [Nat.cast_zero,q]; rfl
  | succ j =>
    rw [Nat.cast_succ,Blocks.Plain.tag,List.cons_append,List.getElem?_cons_succ]
    rcases (show j ≤ (word B).length by omega).eq_or_lt with t|t
    · rw [t,b]
      have g : (word B).length = (Blocks.Rank.digits (word B)).reverse.length := by
        rw [List.length_reverse,Blocks.Rank.digits,List.length_map]
      rw [g,List.getElem?_concat_length]
    have z : j < (Blocks.Rank.digits (word B)).reverse.length := by
      rw [List.length_reverse,Blocks.Rank.digits,List.length_map]; exact t
    rw [a j t,List.getElem?_append_left z,List.getElem?_eq_getElem z,List.getElem_reverse]
    simp only [Blocks.Rank.digits,List.length_map,List.getElem_map]

theorem token_at {l : List Tok} (g : At w s ((W h).R.word l))
    (j : ℕ) (p : j < l.length) :
    m.lang.token w.code (s.start+j) l[j] := by
  have e := (g.literal l).mpr rfl
  rw [Span.literal,bothL,allL] at e
  have q : (l[j],j) ∈ l.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem p)
  have a := e.2 _ q
  rwa [offsetL] at a

namespace Sample
variable {V} (p : V.Sample J T B w i)
include p

theorem part_gt (j : ℕ) : (j:m.X) < J.part := by
  apply V.vt.mp
  rw [V.vn,← p.length]
  exact T.deep j

theorem export_prefix (b : T.d 0=Blocks.Plain.sep) :
    List.IsPrefix (Blocks.Plain.tag B) (T.seed J.depth) := by
  have z := p.last_iff.mp b
  obtain ⟨s,g⟩ := get_last p.issued.proof
  have e := g.atPos.end_eq
  rw [sw] at e
  have y := g.eq.trans p.issued.len
  have l : ((word B).length:m.X)+1 < J.part := by
    simpa only [Nat.cast_succ] using p.part_gt ((word B).length+1)
  apply from_tag p.issued.limit b
  · rcases g.line.begins with u|⟨j,r,t⟩
    · exfalso; counting [p.sheet.strict]
    rw [← V.vn,← V.vo,← V.plus]
    exact p.reads l (l := j) (by counting) t
  intro j h'
  let k := (word B).length-1-j
  have f : k < (word B).length := by unfold k; omega
  have v : k+j+1=(word B).length := by unfold k; omega
  have r := congrArg (Nat.cast : ℕ → m.X) v
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at r
  rw [← V.vn,← V.vo,← V.plus]
  apply p.reads (l := s.start+(k:m.X))
  · simpa only [Nat.cast_succ] using p.part_gt (j+1)
  · counting
  exact token_at g.atPos k f

end Sample


end
end Rank.Face

