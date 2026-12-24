import Rank.LiftLast

/-!
# The checked separator counts force a transition in each required field
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} 


theorem end_suffix (g : Block w r) (b : Bar w j) (e : j+1=r.top)
    (L : Book r .line) (l : i < r.m) (d : L.Delta i r.m x) :
    0 < x := by
  obtain ⟨a,h⟩ := pred (show 0 < r.m by counting [g.setup.size])
  rw [top,← h,← add_assoc] at e
  have q := add_right_cancel e
  have t := ((L.step a (by counting)).resolve_right
    (fun y => y.1 ((line_hit g.eq _).mpr (q ▸ b)))).2
  obtain ⟨v,r',_⟩ := L.diff (show i ≤ a by counting) (le_self_add.trans h.le)
  have u := d.unique (r'.join (y := 1) (t.symm.trans (congrArg L.f h)))
  rw [u]
  exact add_pos_of_nonneg_of_pos (Engine.nn _) zero_lt_one

theorem page_lit (g : Block w r) (b : Bar w j) (e : j+1=r.top) :
    Rank.Pages A (V.val (r.pages .line)) (V.val r.base)
      (V.val r.m) (V.val r.ell) (V.val r.page) := by
  intro k z l p
  obtain ⟨i,rfl⟩ := V.full _ z l
  rw [← V.times,V.vt] at p
  obtain ⟨L⟩ := g.setup.book .line h
  obtain ⟨x,d,_⟩ := L.diff p.le le_rfl
  have cell := ((g.setup.decode g.digits L h (g.good _)).2.2 _ ⟨p,⟨i,rfl⟩⟩ x).mpr d
  have u := V.lift_lit (g.setup.cell_iff.mp cell).2 (end_suffix g b e L p d)
    (by rw [Engine.width,ell]; counting [lmono d.bound])
  rwa [place,Engine.width,V.plus,V.times,V.num,V.times,V.plus,V.num] at u

theorem row_lit (g : Block w r) (b : Bar w j) (e : j+1=r.top)
    (d : 1 < r.h) (f : r.fill i n) (a : r.piece i) (p : i+n=r.m) (k : r.key i x) :
    Row A (V.val (r.table .line)) (V.val r.base) (V.val x)
      (V.val r.localWidth) (V.val r.h) := by
  intro c z l u
  obtain ⟨t,rfl⟩ := V.full _ z (zero_le_one.trans l)
  rw [V.ve] at u
  rw [V.lower] at l
  have y := (g.setup.piece_iff.mp a).1
  obtain ⟨L⟩ := g.setup.book .line h
  obtain ⟨v,bv⟩ := Rev.total L y.le t
  have table := (counters_iff.mp (g.good .line)).1
  have s := (read_iff g.setup.tape_width).mp
    ((g.setup.dictionary_iff L table d a k u).mpr bv)
  obtain ⟨o,q⟩ := diff (min_le_right t n)
  rw [add_comm] at q
  have c := bv.read f q
  rw [p] at c
  have q1 : 0 < n := by counting
  have mp : 0 < min t n := lt_min (pos_iff.mpr l) q1
  have v1 := end_suffix g b e L (by counting : i+o < r.m) c
  have narrow : m.R.len v < r.localWidth := by
    have w' := lmono (bv.bound.2.trans (show r.h ≤ 3*r.h+1 by counting [Engine.nn r.h]))
    rw [localWidth]
    counting
  have lit := V.lift_lit s v1 narrow
  rwa [address,V.plus,V.times,V.lift_pair] at lit


end
end Rank.Face

