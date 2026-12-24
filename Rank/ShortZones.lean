import Rank.PartitionOf

/-!
# Sharp formulas for short intervals, their maximum and the surviving tokens
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v u x y z : Text h} {i j k n a b l o d : m.X} {s t : m.Pos} {r : m.Page} {I : m.Source} {U : Theory}


section
variable {D : Type} [Variables m D] {f g : D → m.X}

def Light (w : Text h) (I : m.Source) (i : m.X) :=
  i=0 ∨ ∃ j, j ≤ size w ∧ j+1=i ∧ I.marks j

theorem clipped (I : m.Source) (w : Text h) (q : i ≤ size w) :
    Flag I i ↔ Light w I i := by
  exact or_congr Iff.rfl ⟨fun ⟨j,e,f⟩ => ⟨j,le_self_add.trans (e.le.trans q),e,f⟩,
    fun ⟨j,_,e,f⟩ => ⟨j,e,f⟩⟩

theorem light_scan (w : Text h) (I : m.Source) (u : m.Local f) :
    m.Scan fun x => Light w I (f x) := by
  unfold Light
  apply Scan.or (by scanning)
  apply (size_small w).ex
  have := u.lift (B := m.X)
  exact Scan.and (by scanning) ((scan_mark I).pre (Local.last m))

theorem zone_scan (w : Text h) (I : m.Source) (u : m.Local f) (v : m.Local g) :
    m.Scan fun x => Zone w I (f x) (g x) := by
  let C (x : D) := ∀ i, i ≤ size w → f x < i → i < g x → ¬Light w I i
  have c : m.Scan C := by
    unfold C
    apply (size_small w).all
    have fu := u.lift (B := m.X)
    have := v.lift (B := m.X)
    apply Scan.imp (by scanning)
    apply Scan.imp (by scanning)
    exact (light_scan w I (Local.last m)).neg
  refine ((u.lt v).and ((v.le (Local.fixed (size w))).and ((light_scan w I u).and
    ((light_scan w I v).and c)))).congr ?_
  intro x
  constructor
  · rintro ⟨a,b,d,e,t⟩
    refine ⟨a,b,(clipped I _ (a.le.trans b)).mpr d,(clipped I _ b).mpr e,?_⟩
    intro i l z u
    have k := z.le.trans b
    exact t i k l z ((clipped I _ k).mp u)
  intro q
  exact ⟨q.lt,q.hi,(clipped I _ (q.lt.le.trans q.hi)).mp q.left,
    (clipped I _ q.hi).mp q.right,
    fun _ b l t a => q.clear _ l t ((clipped I _ b).mpr a)⟩

end

def ShortSize (w : Text h) (I : m.Source) (n d : m.X) :=
  ∃ i, i ≤ size w ∧ Zone w I i (i+d) ∧ d<n

theorem short_size_scan (w : Text h) (I : m.Source) (n : m.X) :
    m.Scan (ShortSize w I n) := by
  unfold ShortSize
  apply (size_small w).ex
  apply Scan.and
  · apply zone_scan <;> scanning
  scanning

theorem maximum_short (w : Text h) (I : m.Source) (n : m.X) :
    ∃ d, (d=0 ∨ ShortSize w I n d) ∧ ∀ j, ShortSize w I n j → j ≤ d := by
  obtain ⟨i,_,v,b⟩ := previous (short_size_scan w I n) (size_small w).succ
  have u {j} (l : ShortSize w I n j) : j < i := by
    obtain ⟨a,_,q,_⟩ := (show ShortSize w I n j from l)
    exact lt_of_not_ge fun e => b _ e (next_iff.mpr (le_add_self.trans q.hi)) l
  rcases v with rfl|⟨j,rfl,p⟩
  · exact ⟨0,.inl rfl,fun _ t => (u t).le⟩
  exact ⟨j,.inr p,fun _ t => next_iff.mp (u t)⟩

def Keep (w : Text h) (I : m.Source) (n k : m.X) :=
  ∃ i, i ≤ size w ∧ ∃ j, j ≤ size w ∧ Zone w I i j ∧ i ≤ k ∧ k < j ∧ j<i+n

theorem keep_scan (w : Text h) (I : m.Source) (n : m.X) : m.Scan (Keep w I n) := by
  unfold Keep
  apply (size_small w).ex
  apply (size_small w).ex
  apply Scan.and
  · apply zone_scan <;> scanning
  scanning

theorem Zone.keep (q : Zone w I i j) (a : i ≤ k) (b : k < j) :
    Keep w I n k ↔ j<i+n := by
  constructor
  · rintro ⟨l,_,t,_,d,y,u,g⟩
    obtain ⟨rfl,rfl⟩ := d.eq q (y.trans_lt b) (a.trans_lt u)
    exact g
  exact fun g => ⟨i,(a.trans b.le).trans q.hi,j,q.hi,q,a,b,g⟩


end
end Rank.Print

