import Blocks.Unbroken

/-!
# A finite exclusion theorem for the rooted parser

The three spacing hypotheses are statements purely about bit changes of
the given numbers. They apply uniformly to possible vertex offsets. With
them, a forbidden proof would yield an ordinary derivation from the
allowed hypotheses of explicitly bounded bit length.

This is a finite combinatorial theorem over Nat. The transfer to a
nonstandard ambient model and the production of spacing there are
separate parts of the argument.
-/

namespace Blocks.Plain
open SIT SIT.Replay Blocks.Search Blocks.Graph
open Blocks.Stream (span)
open Blocks.Rank (reserve Near key piece bits_le bits_mono price price_pos level R piece_hi page)

structure Sources (src : List Chunk) (P : List Fm) (N h d q : Nat) : Prop where
  capacity : 16*2^(reserve d+q) ≤ bits N
  long : reserve d+q ≤ h
  uniform : ∀ s ∈ src, width s = h
  exports : ∀ s ∈ src, s.claim ∈ P
  cover : ∀ s ∈ src, s.claim.len+2 ≤ d
  intact : ∀ s ∈ src, Intact s

def Pool (src : List Chunk) (h y : Nat) :=
  ∃ s ∈ src, ∃ u ∈ parts (text s) h, key u = y

def Far (src : List Chunk) (h q b : Nat) :=
  ∀ y, Pool src h y → ¬ Near q b y

/-- The admissible size parameters N and U bound the small and all
vertices respectively. H controls one small vertex, J a run. -/
structure Spacing (src : List Chunk) (t : TapeSet) (N U h q H J : Nat) : Prop where
  rows : ∀ a m b, N ≤ m → m ≤ U → m < b^16 → b^16 ≤ 2^21*(m)^5 →
    Far src h q b →
    let j := piece (bits (m))
    ¬ Net t.dict a (j*hop j b) (2*hop j b)
  pages : ∀ a m, H < m → m < N → ¬ Net t.page a (8*m) (8*page (bits (m)))
  masks : ∀ a, ¬ Net t.ends a (J+1) (H+1)

def keepSmall (N : Nat) (s : Chunk) := decide (span s < N)

variable {src : List Chunk} {P F : List Fm} {vs ws : List Vertex} {v w : Vertex}
  {t : TapeSet} {N U h d q H J k L r c u : Nat}

theorem pays {m : Nat} (g : 1 < piece (bits m)) : price (piece (bits m)) ≤ m := by
  by_cases hz : m = 0
  · subst m; have := Rank.piece_lo g; have := bits_le 0
    have := Nat.one_le_two_pow (n := piece (bits 0)); omega
  have z := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_right (Rank.piece_lo g) 1)) (bits_lo hz)
  unfold price
  omega

theorem width_gt (g : Sources src P N h d q) (heavy : N ≤ space w) :
    reserve d+q ≤ width w.seg ∧ 1 < width w.seg := by
  rw [width_eq]
  have e := level (Nat.le_trans g.capacity (bits_mono heavy))
  refine ⟨e,?_⟩
  have p := Nat.one_le_two_pow (n := d)
  unfold reserve at e
  exact Nat.lt_of_lt_of_le (by omega) e

theorem large_lemma (g : Sources src P N h d q) (sp : Spacing src t N U h q H J)
    (ht : Pass .line vs t) (hu : size vs ≤ U)
    (hw : w ∈ vs) (lemmaV : w.link = false) (heavy : N ≤ space w) :
    w.claim ∈ P ∧ price h ≤ space w := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hw
  have ⟨room,gt⟩ := width_gt g heavy
  have bound : space w ≤ U := by rw [size_cat,size_cons] at hu; omega
  have ne : ¬ Far src h q (lastKey w.seg) := by
    intro bad
    have out := sp.rows (rowOrigin (32*size pre) (width w.seg) (lastKey w.seg)) _ _
      heavy bound (last_lower w.seg) (last_upper gt) bad
    dsimp only at out
    rw [← show width w.seg = piece (bits (space w)) from width_eq _] at out
    exact out (piece_net ht lemmaV gt)
  have hit : ∃ y, Pool src h y ∧ Near q (lastKey w.seg) y :=
    Classical.byContradiction (fun hn => ne (fun y hy hz => hn ⟨y,hy,hz⟩))
  obtain ⟨_,⟨s,hs,x,hx,rfl⟩,near⟩ := hit
  obtain ⟨eq,he⟩ := near.prefix (d := d)
    (by rw [last_length]; exact room)
    (by rw [part_length hx]; exact g.long)
  have dep : width w.seg = h := (last_length w.seg).symm.trans (eq.trans (part_length hx))
  constructor
  · rw [← g.uniform s hs] at hx
    change w.seg.claim ∈ P
    rw [← (identify (g.intact s hs) (g.cover s hs) hx he.symm)]
    exact g.exports s hs
  · rw [← dep,width_eq]
    exact pays ((width_eq w.seg) ▸ gt)

theorem small_lemma (sp : Spacing src t N U h q H J) (ht : Pass .line vs t)
    (hw : w ∈ vs) (lemmaV : w.link = false) (small : space w < N) : space w ≤ H := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp hw
  apply Nat.le_of_not_gt
  intro hn
  apply sp.pages (32*size pre) _ hn small
  have net := page_net ht lemmaV
  unfold R at net
  rw [text_length] at net; exact net

theorem claims_rank_size (w : Vertex) : w.claim.len < space w := by
  unfold Vertex.claim space span Chunk.lines
  rw [Words.proofWord_append,List.length_append,Words.proofWord,
    List.length_append,Words.word_length,List.length_cons]
  omega

theorem leaves (g : Sources src P N h d q) (sp : Spacing src t N U h q H J)
    (ht : Pass .line vs t) (hu : size vs ≤ U)
    (hp : ∀ a ∈ P, a.len ≤ H) : LeafBound vs H := by
  intro w hw e
  by_cases h : N ≤ space w
  · exact hp _ (large_lemma g sp ht hu hw e h).1
  · have := small_lemma sp ht hw e (Nat.lt_of_not_ge h)
    have := claims_rank_size w
    omega

structure BoundedParts (vs : List Vertex) (P : List Fm) (N h H : Nat) : Prop where
  delete : ∀ w ∈ vs, keepSmall N w.seg = false → w.claim ∈ P ∧ price h ≤ space w
  keep : ∀ w ∈ vs, keepSmall N w.seg = true → space w ≤ H+1

theorem all_parts (g : Sources src P N h d q) (sp : Spacing src t N U h q H J)
    (pr : Proof S (vs ++ [v])) (ht : Pass .line (vs ++ [v]) t) (hu : size (vs ++ [v]) ≤ U)
    (hp : ∀ a ∈ P, a.len ≤ H) (hv : v.claim.len ≤ H) (hn : H+2 < N) :
    BoundedParts (vs ++ [v]) P N h H := by
  have leaf := leaves g sp ht hu hp
  constructor
  · intro w hw he
    have hw' : N ≤ space w := Nat.le_of_not_gt (of_decide_eq_false he)
    cases e : w.link with
    | true => have := pr.link_span leaf hv hw e; unfold space at hw'; omega
    | false => exact large_lemma g sp ht hu hw e hw'
  · intro w hw he
    cases e : w.link with
    | true => exact pr.link_span leaf hv hw e
    | false => exact Nat.le_succ_of_le (small_lemma sp ht hw e (of_decide_eq_true he))

theorem runs_bounded (sp : Spacing src t N U h q H J)
    (ht : Pass .line vs t) (parts : BoundedParts vs P N h H) : Runs (keepSmall N) vs J := by
  rintro ws ⟨pre,post,rfl⟩ small
  by_cases z : ws = []
  · simp [z]
  have run := run_net ht z (d := H+1) fun w hw => parts.keep w
    (List.mem_append_left _ (List.mem_append_right _ hw)) (small w hw)
  exact Nat.le_of_not_gt (fun e => sp.masks _ (run.shorten e))

/-- Any excluded final conclusion has to be reached at bounded cost in
the ordinary calculus with the allowed formulas as hypotheses. -/
theorem extraction (g : Sources src P N h d q)
    (sp : Spacing src t N (price h*c) h q H (u*L))
    (pr : Proof S (vs ++ [v])) (ht : Pass .line (vs ++ [v]) t)
    (hu : size (vs ++ [v]) ≤ price h*c)
    (hp : ∀ a ∈ P, a.len ≤ H) (hv : v.claim.len ≤ H) (hn : H+2 < N)
    (outside : v.claim ∉ P) (hf : v.claim ∈ F)
    (no : search P F k = false) (hl : L ≤ r*k) :
    ∃ p, Derivation S P (p ++ [v.claim]) ∧
      cost weight (p ++ [v.claim]) ≤ (c+1)*u*L ∧
      bits (cost weight (p ++ [v.claim])) <
        max (start P F) (allowance recordFactor*((c+1)*u)*r) := by
  have parts := all_parts g sp pr ht hu hp hv hn
  have cost := (runs_bounded sp ht parts).total (price_pos h)
    (fun w hw e => (parts.delete w hw e).2) hu
  rw [← Nat.mul_assoc] at cost
  exact extract_bound pr (fun w hw e => (parts.delete w hw e).1) outside hf no cost hl

end Blocks.Plain

