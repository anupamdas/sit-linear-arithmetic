import Rank.ShortTail

/-!
# Short ordinary proofs extracted from the exact relational sentence
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {I : m.Source} {U : Theory} {l o d : m.X} {N α β γ : K}


theorem ground (s : Standard m.R.graphs) (n : ℕ) : s.emb n = (n:m.X) := by
  induction n with
  | zero => rw [Blocks.Ground.zero,Nat.cast_zero]; rfl
  | succ n ih => rw [Blocks.Ground.succ,ih,Nat.cast_succ]; rfl

theorem word_standard (h : m.Upper) (a : Fm) :
    ((W h).R.word (word a)).code = V.standard a := by
  rw [(W h).R.word_code,emb,standard,ground]
  rfl

theorem accepted (L : Atlas G P) (q : Threshold G (V.val n) α)
    (a : Fm) (f : a ∉ P) {σ : Val (V.domain G).El}
    (s : (V.domain G).ops.graphs.sat σ (box .pind a)) :
    ∃ w, From (halfRating (m := m) V.theory) P w ((W V.theory).R.word (word a)) ∧
      Modest α (V.val (size w)) := by
  obtain ⟨t,ρ,y,d,b,e⟩ := (box_in_domain .pind (V.domain G) V.theory.toBasic
    (V.printed_length G) (V.lengths G) a σ).mp s
  let I : m.Source := onValues .pind m.R ρ
  let h : m.Upper := V.theory
  obtain ⟨w,r⟩ := shape_word (I := I) h e
  have g := verified r e
  have p : I.p=t := b.1 0 (by omega)
  have present : Present G (V.reading g) :=
    V.present_of g (by rw [p]; exact y) (d 2) (d 12) (d 14)
  obtain ⟨_,v,_,u,c⟩ := g.finish
  have ca : I.a = V.standard a := b.1 1 (by omega)
  have eq := FragWord.Word.code_inj (W h).ind
    (c.trans (ca.trans (V.word_standard h a).symm))
  rw [eq] at u
  exact V.short_tail g (halfRating h) L q present u (fun p => f (provided_iff.mp p))

/-- Purely ambient ordinary proofs from the fixed context P. Neither
the masked checker nor the sparse model occurs in this definition. -/
def NoShort (P F : List Fm) (α : K) :=
  ∀ a ∈ F, ∀ w, From (halfRating (m := m) V.theory) P w ((W V.theory).R.word (word a)) →
    ¬ Modest α (V.val (size w))

theorem refuse (L : Atlas G P) (q : Threshold G (V.val n) α)
    (e : V.NoShort P F α) (a : Fm) (ha : a ∈ F) (f : a ∉ P) :
    (V.domain G).ops.graphs.Valid (Form.neg (box .pind a)) := by
  intro σ s
  obtain ⟨w,c,b⟩ := V.accepted L q a f (σ := σ) s
  exact e a ha w c b


end
end Rank.Face

