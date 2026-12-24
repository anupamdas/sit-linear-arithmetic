import Blocks.Nets
import Blocks.Decision

/-!
# Counting short runs and deleting large vertices

The assumptions bound a run by its printed length. The number of runs
is controlled by the cost of intervening deleted vertices.
-/
namespace Blocks.Graph
open SIT SIT.Replay SIT.Words Blocks.Stream Blocks.Search

def skip (keep : Chunk → Bool) : List Vertex → Nat
  | [] => 0
  | v::vs => if keep v.seg then skip keep vs else skip keep vs + 1

def front (keep : Chunk → Bool) : List Vertex → List Vertex
  | [] => []
  | v::vs => if keep v.seg then v :: front keep vs else []

def Segment (vs ws : List Vertex) := ∃ pre post, vs = pre ++ ws ++ post

def Runs (keep : Chunk → Bool) (vs : List Vertex) (d : Nat) :=
  ∀ ws, Segment vs ws → (∀ v ∈ ws, keep v.seg = true) → size ws ≤ d

def remainder (keep : Chunk → Bool) (vs : List Vertex) := size (vs.filter (fun v => keep v.seg))

variable {vs ws pre post : List Vertex} {v : Vertex} {keep : Chunk → Bool}
  {d n a c k L r : Nat} {l P F : List Fm}

theorem Runs.rest (h : Runs keep (v::vs) d) : Runs keep vs d := by
  rintro ws ⟨pre,post,rfl⟩ he
  exact h ws ⟨v::pre,post,rfl⟩ he

theorem prefix_good (keep : Chunk → Bool) (vs : List Vertex) :
    (∃ post, vs = front keep vs ++ post) ∧ (∀ v ∈ front keep vs, keep v.seg = true) := by
  induction vs with
  | nil => exact ⟨⟨[],rfl⟩,by simp [front]⟩
  | cons v vs ih =>
    cases e : keep v.seg with
    | false =>
      rw [front,if_neg (by simp [e])]
      exact ⟨⟨_,rfl⟩,by simp⟩
    | true =>
      obtain ⟨⟨post,h⟩,hg⟩ := ih
      rw [front,if_pos e]
      exact ⟨⟨_,congrArg (v :: ·) h⟩,by simpa [e] using hg⟩

theorem Runs.first (h : Runs keep vs d) : size (front keep vs) ≤ d := by
  obtain ⟨⟨post,g⟩,e⟩ := prefix_good keep vs
  exact h _ ⟨[],_,g⟩ e

theorem Runs.partial (h : Runs keep vs d) :
    remainder keep vs ≤ size (front keep vs) + skip keep vs * d := by
  induction vs with
  | nil => simp [remainder,front,skip]
  | cons v vs ih =>
    have p := ih h.rest
    have q := h.rest.first
    unfold remainder at p ⊢
    cases e : keep v.seg <;>
      simp only [skip,front,e,if_true,Bool.false_eq_true,if_false,List.filter_cons,size_nil,
        size_cons,Nat.succ_mul] <;> omega

theorem skip_le (h : ∀ v ∈ vs, keep v.seg = false → n ≤ space v) :
    n*skip keep vs ≤ size vs := by
  induction vs with
  | nil => simp [skip]
  | cons v vs ih =>
    have g := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [size_cons,skip]
    split
    · omega
    · rename_i e
      have := h _ (List.mem_cons_self ..) (Bool.eq_false_iff.mpr e)
      rw [Nat.mul_succ]
      omega

theorem Runs.total (h : Runs keep vs d) (hn : 0 < n)
    (lower : ∀ v ∈ vs, keep v.seg = false → n ≤ space v)
    (total : size vs ≤ n*c) : remainder keep vs ≤ (c+1)*d := by
  have hs := Nat.le_of_mul_le_mul_left (Nat.le_trans (skip_le lower) total) hn
  have := Nat.mul_le_mul_right d hs
  have := h.partial
  have := h.first
  rw [Nat.succ_mul]
  omega

theorem line_cost (l : List Fm) :
    cost weight l = (proofWord l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cost,weight,proofWord,List.length_append,word_length,List.length_cons,ih]
    omega

theorem kept_eq (keep : Chunk → Bool) (vs : List Vertex) :
    cost weight (Kept keep (chunks vs)) = remainder keep vs := by
  have e : (chunks vs).filter keep = chunks (vs.filter (fun v => keep v.seg)) := by
    simp [chunks,List.filter_map,Function.comp_def]
  rw [line_cost,Kept,e]
  rfl

theorem extract_bound (h : Proof S (vs ++ [v]))
    (cover : ∀ w ∈ vs ++ [v], keep w.seg = false → w.claim ∈ P)
    (outside : v.claim ∉ P) (hf : v.claim ∈ F)
    (no : search P F k = false)
    (m : remainder keep (vs ++ [v]) ≤ c*L) (hL : L ≤ r*k) :
    ∃ p, Derivation S P (p ++ [v.claim]) ∧
      cost weight (p ++ [v.claim]) ≤ c*L ∧
      bits (cost weight (p ++ [v.claim])) <
        max (start P F) (allowance recordFactor*c*r) := by
  have hg := h.ordered.good formats_S
  have hp : Covered P keep (chunks (vs ++ [v])) := by
    intro s hs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact cover w hw
  rw [← kept_eq] at m
  rw [chunks_cat,chunks_one] at hp hg m
  obtain ⟨p,e,g⟩ := hg.extract_final hp outside
  have hb := extracted_small hg hp outside hf
    (fun ht => Bool.false_ne_true (no.symm.trans (search_iff.mpr ht))) m hL
  rw [e] at hb m
  exact ⟨p,g,m,hb⟩

end Blocks.Graph

