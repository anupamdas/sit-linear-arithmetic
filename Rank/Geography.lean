import Rank.MapSize

/-!
# Choosing the first length for a given key depth
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


theorem growing {x : m.X} (u : Unlimited (V.val x)) : Unlimited (V.val (m.R.len x)) :=
  A.deep_power (V.int _) (u.mono (V.limit _).le)

theorem large_num {x : m.X} (u : Unlimited (V.val x)) (d : ℕ) : (d : m.X) < x :=
  V.vt.mp (by rw [V.vn]; exact u _)

omit V in
theorem power_bits (x : m.X) (d : ℕ) : m.R.len (x^d) ≤ d*m.R.len x + 1 := by
  induction d with
  | zero => simp [lone]
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    apply (lprod _ _).trans
    counting

structure Sized (J : Sheet m) (n : m.X) (d : ℕ) : Prop where
  setting : V.Landscape J
  zone : ∀ P, Threshold (setting.grid P) (V.val n) (V.val (m.R.len n))
  space : J.page*n^d+J.part < J.total
  pages : J.part < J.page

theorem choose_width (u : Unlimited (V.val n)) (d : ℕ) :
    ∃ l i : m.X, 64 ≤ l ∧ 64*m.R.len n ≤ l ∧ 8*m.R.len (n^d) ≤ l ∧
      PieceSize l i ∧ V.val l = 16*A.P (V.val i) ∧
      Modest (V.val (m.R.len n)) (V.val l) ∧ Unlimited (V.val l) := by
  let z := ((d:m.X)+4)*m.R.len n
  let i := m.R.len z
  have l : 0 < m.R.len n := V.vpos.mp (V.growing u).pos
  have y : z=(d:m.X)*m.R.len n + 4*m.R.len n := add_mul ..
  have ul : Unlimited (V.val z) := (V.growing u).mono (V.ve.mpr
    (by counting [Engine.nn ((d:m.X)*m.R.len n)]))
  have b : 1 < i := V.vt.mp (by rw [V.vo]; exact (V.growing ul).big)
  obtain ⟨v,e⟩ := edge_exists (V.all_small i)
  have f : z ≤ v := edge_le e le_rfl
  have g := edge_le' e (show i ≤ m.R.len z from le_rfl)
  have q : 64*m.R.len n ≤ 16*(v+1) := by counting [Engine.nn ((d:m.X)*m.R.len n)]
  refine ⟨16*(v+1),i,by counting, q,by counting [power_bits n d],
    .inr ⟨b,(rounded_length e).symm⟩,?_,?_,?_⟩
  · rw [V.times,V.num,V.lift_edge e]
  · have h : 16*(v+1) ≤ ((32*(d+5):ℕ):m.X)*m.R.len n := by
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,mul_assoc,add_mul]
      counting
    have h' := V.ve.mpr h
    rw [V.times (↑(32 * (d+5) : ℕ)),V.vn] at h'
    exact ⟨_,h'⟩
  · exact ul.mono (V.ve.mpr (by counting [Engine.nn v]))


end
end Rank.Face

