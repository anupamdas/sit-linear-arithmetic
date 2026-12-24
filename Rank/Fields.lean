import Rank.LitFields

/-!
# Numerical fields of the actual final piece
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} 


theorem last_piece (d : Setup r) :
    ∃ i n, r.piece i ∧ r.fill i n ∧ 0 < n ∧ i+n=r.m := by
  obtain ⟨a,l⟩ := pred (show 0 < r.m by counting [d.size])
  obtain ⟨i,g,b,p⟩ := floor_exists (d.small.mono (show a ≤ r.m by counting)) d.hp
  have t : i < r.m := by counting
  obtain ⟨n,q⟩ := diff t.le
  have c : r.m ≤ i+r.h := by counting
  exact ⟨i,n,d.piece_iff.mpr ⟨t,g⟩,(fill_iff ..).mpr
    ((min_eq_right c).trans q.symm),by counting,q⟩

theorem lift_fields (g : Block w r) (b : RangeLine w s) (e : s.stop+1=r.top) (p : At w s v) :
    Rank.Fields A (V.val (r.table .line)) (V.val (r.pages .line)) (V.val r.m) (V.val v.code) := by
  refine ⟨_,_,_,_,V.val r.base,V.val r.base,V.dimensions_m g.setup,V.page_m g.setup,
    V.page_lit g b.ends e,?_⟩
  intro l
  obtain ⟨i,n,y,f,t,z⟩ := last_piece g.setup
  have d : 1 < r.h := V.vt.mp (by rw [V.vo]; exact l.big)
  obtain ⟨x,_,k,_⟩ := g.setup.find_key d g.digits (g.setup.piece_iff.mp y).1
  obtain ⟨T,c,r'⟩ := V.to_trail g.setup l k
  refine ⟨T,_,_,c.1,?_,c.finish g f t z b p e⟩
  rw [r',c.1]
  exact V.row_lit g b.ends e d f y z k


end
end Rank.Face

