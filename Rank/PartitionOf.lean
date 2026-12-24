import Rank.ZoneLines

/-!
# Reading every cut directly from the checked word
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {I : m.Source} {U : Theory} {l o d : m.X} {N α β γ : K}


def partition (p : Verified w I U) : Partition A where
  total := V.val (size w)
  cut f := ∃ i, Flag I i ∧ i ≤ size w ∧ V.val i = f
  seg f g z := ∃ i j v, Zone w I i j ∧ Written w j v ∧
    V.val i=f ∧ V.val j=g ∧ V.val v.code=z
  left := ⟨0,flag_zero I,Engine.nn _,V.vz⟩
  right := ⟨_,p.final_flag,le_rfl,rfl⟩
  pos := V.vpos.mpr p.positive
  valid := by
    rintro _ ⟨i,_,l,rfl⟩
    exact ⟨V.int _,V.nn _,V.ve.mpr l⟩
  ends := by
    rintro _ _ _ ⟨i,j,_,z,_,rfl,rfl,_⟩
    exact ⟨⟨i,z.left,z.lt.le.trans z.hi,rfl⟩,⟨j,z.right,z.hi,rfl⟩,V.vt.mpr z.lt⟩
  covers := by
    rintro _ _ c ⟨a,f,_,rfl⟩ ⟨b,g,y,rfl⟩ h t l
    obtain ⟨i,rfl⟩ := V.full _ h ((V.nn a).trans t)
    rw [V.ve] at t
    rw [V.vt] at l
    obtain ⟨u,v,z,q,e⟩ := p.covering (l.trans_le y)
    obtain ⟨w',c⟩ := p.exported z.right ((Engine.nn u).trans_lt z.lt) z.hi
    exact ⟨_,_,_,⟨u,v,w',z,c,rfl,rfl,rfl⟩,V.ve.mpr (z.after f (t.trans_lt e)),
      V.ve.mpr (z.before g (q.trans_lt l)),V.ve.mpr q,V.vt.mpr e⟩

theorem mass (_z : Zone w I i j) (a : r.b=i) (b : r.top=j) :
    V.val j-V.val i=V.val r.m := by
  rw [← b,← a,top,V.plus,add_sub_cancel_left]

def reading (p : Verified w I U) : Reading V (V.partition p) where
  mask := I.mask
  dict := I.table .line
  page := I.pages .line
  isolated := by
    rintro _ _ _ ⟨i,j,_,z,_,rfl,rfl,_⟩
    obtain ⟨j,rfl⟩ := pred ((Engine.nn i).trans_lt z.lt)
    exact ⟨j,by rw [V.plus,V.vo],(flag_next ..).mp z.right,p.isolated z.right⟩
  data := by
    rintro _ _ _ ⟨i,j,v,z,⟨s,t,c,a⟩,rfl,rfl,rfl⟩
    obtain ⟨r,e,b,u,g,_⟩ := p.block z
    rw [← e,V.mass z b u]
    exact V.lift_fields g t (c.trans u.symm) a

theorem present_of (p : Verified w I U) (f : V.present G I.p)
    (u : V.present G I.mask) (a : V.present G (I.table .line))
    (b : V.present G (I.pages .line)) : Present G (V.reading p) :=
  ⟨f.length.mono (V.ve.mpr (by rw [p.word]; exact width_le w)),u,a,b⟩


end
end Rank.Face

