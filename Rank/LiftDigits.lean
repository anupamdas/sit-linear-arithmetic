import Rank.Embed

/-!
# Binary fields and dimensions of an accepted block
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} 


theorem lift_slice (g : Engine.Slice t i j x) :
    A.field (V.val t) (V.val i) (V.val j) = V.val x := by
  obtain ⟨v,d⟩ := edge_exists (V.all_small j)
  obtain ⟨a,b,c⟩ := edge_remainder d (m.R.msp t i)
  have e : x = a :=
    g.unique ⟨b,fun k l => (bit_shift t i k (V.all_small k)).symm.trans (low d l c)⟩
  subst a
  have y := congrArg V.val c
  rw [V.plus,V.times,V.lift_edge d,← msp_add _ _ _ (V.all_small j),
    V.shift,V.shift,V.plus] at y
  unfold Binary.field
  linarith

theorem lift_lit (g : Engine.Slice t i j x) (a : 0 < x) (b : m.R.len x < j) :
    A.Lit (V.val t) (V.val i) (V.val j) := by
  have e : V.val (m.R.len x)+1 ≤ V.val j := by rw [← V.vo,← V.plus,V.ve]; exact step b
  exact ⟨V.int _,V.nn _,V.int _,by linarith [V.nn (m.R.len x)],
    by rw [V.lift_slice g,V.vpos]; exact a,by
      rw [V.lift_slice g]
      exact (V.limit x).trans_le (A.pmono (V.int _) (A.sub (V.int _) A.one) (by linarith))⟩

theorem lift_nibble (g : m.lang.nibble t i x) :
    A.token (V.val t) (V.val i) = V.val x := by
  have e := congrArg V.val ((nibble ..).mp g)
  simp only [V.shift,V.plus,V.times,V.vo,V.num] at e
  unfold Binary.token
  linarith

theorem lift_sentinel (w : Text h) :
    A.part (V.val w.code) (4*V.val (size w)) = 1 := by
  obtain ⟨v,f,b⟩ := word_edge w
  have e := edge_floor f (x := w.code) (q := 1) (t := w.raw)
    (by rw [one_mul,word_code,b]) (word_raw w)
  have y := congrArg V.val e
  rwa [V.shift,V.times,V.num,V.vo] at y

theorem dimensions_m (s : Setup r) :
    Dimensions A (V.val r.m) (V.val r.ell) (V.val r.h) (V.val r.localWidth) := by
  obtain ⟨b,g⟩ := edge_exists s.small_h
  refine ⟨V.lift_length (by counting [s.size]),V.int _,V.lower.mpr (pos_iff.mp s.hp),?_,?_,
    V.lower.mpr (by rw [localWidth]; exact le_add_self),?_⟩
  · intro d
    have f : 1 < r.h := by rwa [← V.vo,V.vt] at d
    have a := V.ve.mpr (edge_16 g (s.hlarge f))
    rwa [V.times,V.lift_edge g,V.num] at a
  · have a := (V.vt.mpr (s.hscale g)).le
    rwa [V.times,V.lift_edge g,V.num] at a
  · have a : r.localWidth ≤ 3*r.h+3 := by
      rw [localWidth]
      counting [lle_self (3*r.h+1)]
    have p := V.ve.mpr a
    simpa only [V.plus,V.times,V.num] using p

theorem page_m (s : Setup r) :
    Rank.Page A (V.val r.m) (V.val r.ell) (V.val r.page) := by
  obtain ⟨v,q,b⟩ := s.pages
  refine ⟨(V.dimensions_m s).len,?_,V.val (m.R.half r.ell),V.int _,?_,?_⟩
  · have l := V.ve.mpr (s.wg.trans s.gpage)
    rwa [Engine.width,V.plus,V.num] at l
  · have l := V.ve.mpr (hfloor r.ell).1
    simpa only [two_mul,V.plus] using l
  · have a : r.page ≤ v+1+(2*r.ell+3) := by
      have d := s.groups.2.2
      rw [Engine.width] at d
      counting [b.2.2,s.key.le s.ep]
    have l := V.ve.mpr a
    rw [V.plus,V.lift_edge q] at l
    simpa only [V.plus,V.times,V.num] using l


end
end Rank.Face

