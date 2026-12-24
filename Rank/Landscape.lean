import Rank.SourceTag

/-!
# A single sparse model for the whole family of desired conclusions
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ}


/-- The ambient scale is chosen at the first length that gives
this piece width. The family consists of all aligned ordinary
proofs of permitted conclusions. -/
structure Landscape (J : Sheet m) : Prop where
  ready : J.Ready
  huge : Unlimited (V.val J.logsize)
  exact_log : V.val J.logsize = 16*A.P (V.val J.part)

def samples (J : Sheet m) (P : List Fm) (T : Trail A) :=
  ∃ B ∈ P, ∃ (w : Text (m := m) V.theory), ∃ i, V.Sample J T B w i

namespace Landscape
variable {V} (d : V.Landscape J)
include d

theorem unlimited : Unlimited (V.val J.part) := by
  have k : Modest (A.P (V.val J.part)) (V.val J.logsize) :=
    ⟨16,by rw [d.exact_log,Nat.cast_ofNat]⟩
  exact A.deep_power (V.int _) (d.huge.down k)

theorem low : 1 ≤ V.val J.logsize :=
  V.lower.mpr (pos_iff.mp (lpos (by counting [d.ready.big])))

def grid (P : List Fm) : Grid A where
  n := V.val J.total
  L := V.val J.logsize
  R := V.val J.page
  key c := ∃ T, V.samples J P T ∧ c=T.final
  nl := d.low
  ln := V.ve.mpr (lle_self _)
  nZ := V.int _
  lZ := V.int _
  limit := V.limit _

theorem page : ∃ j, A.Z j ∧ V.val J.logsize ≤ 2*j+1 ∧ A.P j ≤ V.val J.page := by
  obtain ⟨v,q,b⟩ := d.ready.pages
  refine ⟨_,V.int _,?_,(V.lift_edge q).ge.trans (V.ve.mpr b.2.1)⟩
  have g := V.ve.mpr (hfloor J.logsize).2
  rwa [V.plus,V.times,V.num,V.vo] at g

def atlas (P : List Fm) : Atlas (d.grid P) P where
  sources := V.samples J P
  d := J.depth
  depth := d.ready.depth_pos
  huge := d.huge
  page := d.page
  from_keys _ := Iff.rfl
  exact_depth := by
    rintro T ⟨B,_,w,i,p⟩
    rw [p.length]
    exact d.exact_log
  uniform := by
    rintro T T' ⟨_,_,_,_,a⟩ ⟨_,_,_,_,b⟩
    exact a.uniform b
  exports := by
    rintro T ⟨B,h,w,i,a⟩ g
    exact ⟨B,h,a.export_prefix g⟩

end Landscape


end
end Rank.Face

