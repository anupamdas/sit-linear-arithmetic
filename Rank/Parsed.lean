import Rank.Typed

/-!
# Uniqueness and extraction of subtrees inside checked lines
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok}


open Sharp.Grammar

theorem root_le (a : At w ⟨i,j⟩ x) (b : At w ⟨i,k⟩ y)
    (f : Root x) (g : Root y) (l : j ≤ k) : x = y := by
  obtain ⟨p,q,e,u,_⟩ := b.cut a.le l
  exact f.1.unique g.1 ⟨q,by rw [a.unique u]; exact e⟩

theorem root_unique (a : Sharp.Slice w i x) (b : Sharp.Slice w i y)
    (f : Root x) (g : Root y) : x = y := by
  have u : At w ⟨i,i+size x⟩ x := ⟨a,rfl⟩
  have v : At w ⟨i,i+size y⟩ y := ⟨b,rfl⟩
  rcases le_total (i+size x) (i+size y) with l|l
  · exact root_le u v f g l
  · exact (root_le v u g f l).symm

theorem At.head_iff (g : Block w r) (a : At w ⟨i,j⟩ x) (f : Root x) (k : m.X) :
    (Span.mk (L := m.lang) i k).head r.p :=
  (g.head a (a.nonempty_iff.mpr f.1.ne)).mpr f.2

def Checked (r : m.Page) (U : Theory) (s : m.Pos) : Prop :=
  ∀ i, s.start ≤ i → i < s.stop → r.node U i s.stop

theorem node (r : m.Page) (U : Theory) (i k : m.X) :
    r.node U i k ↔
      ((Span.mk (L := m.lang) i k).head r.p →
        ∃ j, j ≤ m.R.len r.p ∧ j ≤ k ∧ i ≤ j ∧ r.form ⟨i,j⟩ ∧ r.typed U ⟨i,j⟩) ∧
      (¬ (Span.mk (L := m.lang) i k).head r.p → r.blank U i) := by
  read_all [Region.node]

theorem parsed (g : Block w r) (a : At w s x) :
    r.parsed U s ↔ r.form s ∧ Checked r U s := by
  rw [Region.parsed,bothL,windowL]
  exact and_congr_right fun _ =>
    ⟨fun p i l b => p i (b.le.trans (g.eq ▸ a.cap : s.stop ≤ m.R.len r.p)) b l,
     fun p i _ b l => p i l b⟩

theorem Checked.typed (p : Checked r U s) (g : Block w r) (a : At w s x)
    (b : In s r) (clean : NoSep x) (d : Within t s) (q : At w t y)
    (f : Root y) : r.typed U t := by
  have l : t.start < t.stop := q.nonempty_iff.mpr f.1.ne
  have e := (node ..).mp (p t.start d.1 (l.trans_le d.2))
  obtain ⟨j,_,k,u,jf,tj⟩ := e.1 ((g.head q l).mpr f.2)
  obtain ⟨z,v⟩ := at_exists w u (k.trans a.bound)
  have zf := g.root a b clean v ⟨d.1,k⟩ jf
  have eq := root_unique q.sub v.sub f zf
  have je : j = t.stop := v.end_eq.symm.trans ((congrArg (t.start+size ·) eq.symm).trans q.end_eq)
  rw [je] at tj
  exact tj

theorem Block.sorted (g : Block w r) (a : At w s x)
    (b : In s r) (clean : NoSep x) (p : r.parsed U s) : Formed x := by
  obtain ⟨f,c⟩ := (parsed g a).mp p
  refine ⟨(g.form_iff a b clean).mp f,?_⟩
  intro y u e
  obtain ⟨t,d,q⟩ := a.factor u
  exact g.toShape q (d.trans b) (a.noSep clean q d) (q.nonempty_iff.mpr e.1.ne)
    (c.typed g a b clean d q e)

theorem Block.subtree (g : Block w r) (a : At w s x) (f : Formed x)
    (l : s.start ≤ i) (u : i < s.stop) (d : (Span.mk (L := m.lang) i s.stop).head r.p) :
    ∃ j, j ≤ s.stop ∧ ∃ y, At w ⟨i,j⟩ y ∧ Formed y := by
  obtain ⟨p,z,rfl,_,k⟩ := a.cut l u.le
  have ne := k.nonempty_iff.mp u
  obtain ⟨t,⟨q,e⟩,ht⟩ := Sharp.Weight.first_tree (unitDrop (W h)) (minimum (W h))
    (Sharp.Weight.clean_parts f.1.1.clean).2 (f.1.1.suffix_drop ne)
  subst z
  obtain ⟨j,_,b,v,_⟩ := k.split
  refine ⟨j,b,t,v,⟨ht,(g.head v (v.nonempty_iff.mpr ht.ne)).mp d⟩,?_⟩
  exact f.2.inside ⟨p,q,rfl⟩


end
end Rank.Print

