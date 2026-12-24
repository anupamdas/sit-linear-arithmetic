import Rank.Numbers

/-!
# Least cuts and exact numbering at every separator
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos} {r : m.Page} {c : Channel} {U : Theory} {d : Tok} {R : Rating h U} {L : Marks w} {I : m.Source}


theorem previous {P : m.X → Prop} (f : m.Scan P) (b : Small n) :
    ∃ j, j ≤ n ∧ (j = 0 ∨ ∃ k, k+1=j ∧ P k) ∧
      ∀ i, j ≤ i → i < n → ¬P i := by
  have d : m.Scan (fun j => ∀ i, i < n → j ≤ i → ¬ P i) :=
    b.all_lt (b := fun j i => j ≤ i → ¬P i)
      (((Local.first m).le (Local.last m)).imp (f.pre (Local.last m)).neg)
  obtain ⟨j,e,h,g⟩ := d.least b (fun i l a => (l a).elim)
  refine ⟨j,e,?_,fun i l z => h i z l⟩
  rcases (nn j).eq_or_lt with z|z
  · exact .inl z.symm
  obtain ⟨k,rfl⟩ := pred z
  refine .inr ⟨k,rfl,?_⟩
  by_contra bad
  apply g k (lt_add_one _)
  intro i l a
  rcases a.eq_or_lt with rfl|u
  · exact bad
  exact h i l (step u)

theorem findLine (b : i < size w) (d : Bar w i) :
    ∃ j, RangeLine w ⟨j,i⟩ := by
  obtain ⟨j,e,f,g⟩ := previous (scan_bar w) ((size_small w).mono b.le)
  exact ⟨j,e,b,f,d,g⟩

theorem RangeLine.right_of (d : RangeLine w s) (u : Beg w i) (v : i ≤ s.stop) :
    i ≤ s.start := by
  rcases u with rfl|⟨j,rfl,f⟩
  · exact nn _
  exact step (lt_of_not_ge (fun h => d.clean j h ((lt_add_one _).trans_le v) f))

theorem delta_at_bar (L : Marks w) (d : RangeLine w s) :
    L.Delta s.start (s.stop+1) 1 := by
  rw [Ledger.Delta,Marks.same L d.le d.hi.le d.clean]
  exact Marks.rise L d.hi d.ends

theorem index_exists (L : Marks w) (e : r.b ≤ i) (z : i < r.top)
    (g : Block w r) (p : Bar w i) (dn : L.Delta r.b r.top n) :
    ∃ j, j < n ∧ L.Delta (i+1) r.top j := by
  obtain ⟨j,v,_⟩ := L.diff (step z) g.high
  obtain ⟨u,d,_⟩ := L.diff e (z.le.trans g.high)
  have f := Marks.rise L (z.trans_le g.high) p
  have h' := dn.unique ((d.join f).join v)
  exact ⟨j,by counting [nn u],v⟩

theorem rank_unique (L : Marks w) (g : Block w r)
    (u : i < r.top) (v : j < r.top) (d : Bar w i) (e : Bar w j)
    (p : L.Delta (i+1) r.top k) (q : L.Delta (j+1) r.top k) : i = j := by
  have z : L.f (i+1) = L.f (j+1) := add_right_cancel (p.trans q.symm)
  rcases lt_trichotomy i j with l|l|l
  · exact ((Marks.strict L (lt_add_one j) ((step v).trans g.high) e)
      (z.ge.trans (Marks.mono L (step l) (v.le.trans g.high)))).elim
  · exact l
  · exact ((Marks.strict L (lt_add_one i) ((step u).trans g.high) d)
      (z.le.trans (Marks.mono L (step l) (u.le.trans g.high)))).elim

theorem numbered (g : Block w r) (L : Marks w) (l : r.b ≤ s.start) (u : s.stop < r.top)
    (j : m.X) : r.numbered s j ↔ (RangeLine w s ∧ s.start < s.stop) ∧
      L.Delta (s.stop+1) r.top j := by
  rw [Region.numbered,all_cons,all_cons,all_cons,all_nil,and_true,line g.eq (u.trans_le g.high)]
  apply and_congr_right
  rintro ⟨q,_⟩
  rw [lsucc,lsucc,g.count L ((l.trans q.le).trans le_self_add) (step u),
    g.count L l (q.le.trans u.le)]
  refine ⟨And.left,fun t => ⟨t,?_⟩⟩
  rw [add_comm]
  exact (delta_at_bar L q).join t


end
end Rank.Print

