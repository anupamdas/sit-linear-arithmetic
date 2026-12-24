import Blocks.Segments

/-! # Extraction without any graph or restriction on the earlier imports -/
namespace Blocks.Plain.Segments
open SIT SIT.Replay Blocks.Graph Blocks.Search
open Blocks.Stream (span)
open Blocks.Rank (price price_pos)

variable {src ss : List Chunk} {s : Chunk} {P F : List Fm} {t : TapeSet}
  {N U h d q H J k L r c u : Nat}

theorem partition (g : Sources src P N h d q)
    (sp : Spacing src t N U h q H J) (ht : Pass .line (vertices ss) t)
    (hu : size (vertices ss) ≤ U) :
    BoundedParts (vertices ss) P N h H := by
  constructor
  · intro w hw he
    exact large_lemma g sp ht hu hw (all_parsed w hw) (Nat.le_of_not_gt (of_decide_eq_false he))
  · intro w hw he
    exact Nat.le_succ_of_le (small_lemma sp ht hw (all_parsed w hw) (of_decide_eq_true he))

theorem extraction (g : Sources src P N h d q)
    (sp : Spacing src t N (price h*c) h q H (u*L))
    (pr : Good S (ss ++ [s])) (ht : Pass .line (vertices (ss ++ [s])) t)
    (hu : size (vertices (ss ++ [s])) ≤ price h*c)
    (outside : s.claim ∉ P) (hf : s.claim ∈ F)
    (no : search P F k = false) (hl : L ≤ r*k) :
    ∃ p, Derivation S P (p ++ [s.claim]) ∧
      cost weight (p ++ [s.claim]) ≤ (c+1)*u*L ∧
      bits (cost weight (p ++ [s.claim])) <
        max (start P F) (allowance recordFactor*((c+1)*u)*r) := by
  have parts := partition g sp ht hu
  have cost := (runs_bounded sp ht parts).total (price_pos h)
    (fun w hw e => (parts.delete w hw e).2) hu
  rw [← Nat.mul_assoc,← kept_eq,chunks_eq] at cost
  have cover : Covered P (keepSmall N) (ss ++ [s]) := by
    intro w hw he
    exact (parts.delete ⟨w,false⟩ (List.mem_map.mpr ⟨w,hw,rfl⟩) he).1
  obtain ⟨p,e,hp⟩ := pr.extract_final cover outside
  have hb := extracted_small pr cover outside hf
    (fun hh => Bool.false_ne_true (no.symm.trans (search_iff.mpr hh))) cost hl
  rw [e] at hb cost
  exact ⟨p,hp,cost,hb⟩

end Blocks.Plain.Segments

