import Rank.ShortZones

/-!
# Exact progress along each kept or erased block
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory}


abbrev Retained (w : Text h) (I : m.Source) (n : m.X) :=
  Ledger m (size w) (Keep w I n)

theorem retained (w : Text h) (I : m.Source) (n : m.X) :
    Nonempty (Retained w I n) := (keep_scan w I n).ledger h (size_small w)

namespace Retained
variable (L : Retained w I n)

theorem mono (a : i ≤ j) (b : j ≤ size w) : L.f i ≤ L.f j := by
  obtain ⟨v,d,_⟩ := L.diff a b
  exact le_self_add.trans (show L.f i+v=L.f j from d).le

theorem charge (a : i ≤ j) (b : j ≤ size w) : L.f j + i ≤ L.f i + j := by
  obtain ⟨v,d,u⟩ := L.diff a b
  counting [show L.f i+v=L.f j from d]

theorem rise (a : i < size w) (b : Keep w I n i) :
    L.f (i+1) = L.f i+1 := ((L.step _ a).resolve_right fun t => t.1 b).2

theorem select (b : i < L.f (size w)) :
    ∃ j, j < size w ∧ Keep w I n j ∧ L.f j=i := by
  have d : m.Scan (fun j => i < L.f j) :=
    L.use (Local.id m) (Q := fun _ t => i < t) (by scanning)
  obtain ⟨a,g,f,c⟩ := d.least (size_small w) b
  have p : 0 < a := lt_of_not_ge (fun t =>
    f (by rw [t.antisymm (nn _),L.init]; exact nn _))
  obtain ⟨k,rfl⟩ := pred p
  have e := le_of_not_gt (c k (lt_add_one _))
  have l := step_iff.mp g
  rcases L.step k l with ⟨u,y⟩|⟨_,y⟩
  · exact ⟨k,l,u,by counting⟩
  exfalso; counting

theorem strict (b : Keep w I n i) (l : i < j) (u : j ≤ size w) : L.f i < L.f j :=
  (lt_add_one (L.f i)).trans_le ((L.rise (l.trans_le u) b).ge.trans (L.mono (step l) u))

theorem unique (a : Keep w I n i) (b : Keep w I n j) (e : L.f i = L.f j) : i=j := by
  obtain ⟨_,_,_,d,_,_,g,_⟩ := (show Keep w I n i from a)
  obtain ⟨_,_,_,p,_,_,z,_⟩ := (show Keep w I n j from b)
  rcases lt_trichotomy i j with l|l|l
  · exact (L.strict a l (z.le.trans p) e.ge).elim
  · exact l
  exact (L.strict b l (g.le.trans d) e.le).elim

theorem equal (q : Zone w I i j) (f : j < i+n) (l : i ≤ a) (u : a ≤ j) :
    L.f i+a = L.f a+i := by
  have d : m.Scan (fun k => L.f i+k = L.f k+i) :=
    L.use (Local.id m) (Q := fun k v => L.f i+k=v+i) (by scanning)
  refine d.up ((size_small w).mono (u.trans q.hi)) l rfl ?_
  intro k g z e
  have p := z.trans_le u
  rw [L.rise (p.trans_le q.hi) ((q.keep g p).mpr f)]
  counting

theorem flat (q : Zone w I i j) (f : i+n ≤ j) : L.f j=L.f i := by
  refine (L.at_graph (Local.id m) (.fixed (L.f i))).up ((size_small w).mono q.hi) q.lt.le rfl ?_
  intro k l e z
  exact (((L.step _ (e.trans_le q.hi)).resolve_left
    (fun p => ((q.keep l e).mp p.1) f)).2).trans z

end Retained


end
end Rank.Print

