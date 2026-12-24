import Rank.DirPlace

/-!
# All fifteen actual auxiliary words lie in the model
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


namespace Landscape
variable {V} (d : V.Landscape J)
include d

theorem positive_directory (p : J.Issued B w) (q : B ∈ P)
    (g : Block w (reload (J.region w) y f)) (D : Directory m)
    (l : D.size (size w)) (k : D.loaded (reload (J.region w) y f).toInput)
    (c : Channel) : V.present (d.grid P) (D.rows c) ∧
      V.present (d.grid P) (D.groups c) ∧ V.present (d.grid P) (D.pages c) := by
  rw [p.len] at l
  have ⟨r',g',p'⟩ := l c
  rw [← (k c).1] at r' ⊢
  rw [← (k c).2.1] at g' ⊢
  rw [← (k c).2.2] at p' ⊢
  exact ⟨d.small_table p q g r',d.small_group p g g',d.small_page g p'⟩

theorem positive_load (p : J.Issued B w) (q : B ∈ P)
    (g : Block w (reload (J.region w) y f)) (D : Directory m)
    (l : D.size (size w)) (k : D.loaded (reload (J.region w) y f).toInput)
    (a : V.present (d.grid P) x) (u : Ideal (halfRating h) w)
    (j : ℕ) (e : j < Theory.pind.count) :
    V.present (d.grid P) (load x D u j) := by
  have z := d.positive_directory p q g D l k
  match j with
  | 0 => exact a
  | 1 => exact (z .branch).1
  | 2 => exact (z .branch).2.1
  | 3 => exact (z .branch).2.2
  | 4 => exact (z .extra).1
  | 5 => exact (z .extra).2.1
  | 6 => exact (z .extra).2.2
  | 7 => exact (z .leaf).1
  | 8 => exact (z .leaf).2.1
  | 9 => exact (z .leaf).2.2
  | 10 => exact (z .line).1
  | 11 => exact (z .line).2.1
  | 12 => exact (z .line).2.2
  | i+13 =>
    rw [load]
    exact d.flags p g u _ _ (by change i+13 < 15 at e; change _ ≤ 0; omega)

theorem assignment (p : J.Issued B w) (q : B ∈ P)
    (g : Block w (reload (J.region w) y f)) (D : Directory m)
    (l : D.size (size w)) (k : D.loaded (reload (J.region w) y f).toInput)
    (a : V.present (d.grid P) x) (u : Ideal (halfRating h) w)
    {σ : Val m.X}
    (v : Blocks.Varies m.R (Blocks.pair w.code ((W h).R.word (word B)).code)
      σ Theory.pind.count)
    (o : ∀ j, j < Theory.pind.count →
      (onValues .pind m.R σ).tapes j = load x D u j) :
    ∀ j, V.present (d.grid P) (σ j) := by
  intro j
  by_cases b : j < 2 ∨ Theory.pind.count+2 ≤ j
  · rw [v.1 j b,Blocks.pair]
    split
    · exact d.raw p
    · apply small.kept
      rw [small,V.word_nat]
      exact Modest.num _ (d.grid P).one_n
  have t : j-2 < Theory.pind.count := by omega
  have z := o _ t
  simp only [onValues,if_pos t,Nat.sub_add_cancel (by omega : 2 ≤ j)] at z
  rw [z]
  exact d.positive_load p q g D l k a u _ t

end Landscape


end
end Rank.Face

