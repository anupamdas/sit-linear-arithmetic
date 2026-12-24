import Rank.Locations

/-!
# Subintervals, split and header operations in the predicate
-/

namespace Rank.Print

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine
open scoped SIT.Sharp
noncomputable section
variable {m : Engine} {h : m.Upper} {w v x y z a b p : Text h} {i j k d n : m.X} {s u t : m.Pos}


def Within (u s : m.Pos) := s.start ≤ u.start ∧ u.stop ≤ s.stop
theorem Within.refl (s : m.Pos) : Within s s := ⟨le_rfl,le_rfl⟩
theorem Within.trans (g : Within t u) (e : Within u s) : Within t s :=
  ⟨e.1.trans g.1,g.2.trans e.2⟩

theorem At.part (a : At w s x) (b : At w u y) (d : Within u s) :
    ∃ l q, x = l ⋄ y ⋄ q ∧ At w ⟨s.start,u.start⟩ l ∧ At w ⟨u.stop,s.stop⟩ q := by
  obtain ⟨l,t,g,hl,ht⟩ := a.cut d.1 (b.le.trans d.2)
  obtain ⟨v,q,e,f,r⟩ := ht.cut b.le d.2
  rw [g,e,← b.unique f]
  exact ⟨_,_,rfl,hl,r⟩

theorem At.part_of (a : At w s x) (b : At w u y) (d : Within u s) : Sharp.Inside y x :=
  let ⟨l,q,e,_⟩ := a.part b d
  ⟨l,q,e⟩

theorem At.locate (a : At w s (v ⋄ x ⋄ y)) :
    ∃ u, Within u s ∧ At w u x ∧ At w ⟨s.start,u.start⟩ v ∧ At w ⟨u.stop,s.stop⟩ y := by
  obtain ⟨i,l,_,f,g⟩ := a.split
  obtain ⟨j,_,b,t,z⟩ := g.split
  exact ⟨⟨i,j⟩,⟨l,b⟩,t,f,z⟩

theorem At.factor (a : At w s x) (d : Sharp.Inside y x) : ∃ u, Within u s ∧ At w u y := by
  obtain ⟨l,q,rfl⟩ := d
  obtain ⟨u,g,e,_⟩ := a.locate
  exact ⟨u,g,e⟩

theorem At.split_iff (a : At w s x) (F : m.Pos → m.Pos → Prop)
    (P : Text h → Text h → Prop)
    (e : ∀ i y z, At w ⟨s.start,i⟩ y → At w ⟨i,s.stop⟩ z →
      (F ⟨s.start,i⟩ ⟨i,s.stop⟩ ↔ P y z)) :
    s.split w.code F ↔ ∃ y z, x = y ⋄ z ∧ P y z := by
  rw [Span.split,betweenL]
  constructor
  · rintro ⟨i,_,r,l,d⟩
    obtain ⟨y,z,k,f,g⟩ := a.cut l r
    exact ⟨y,z,k,(e _ _ _ f g).mp d⟩
  · rintro ⟨y,z,rfl,b⟩
    obtain ⟨i,l,r,f,g⟩ := a.split
    exact ⟨i,r.trans a.cap,r,l,(e i y z f g).mpr b⟩

theorem At.part_iff (a : At w s x) (F : m.Pos → Prop) (P : Text h → Prop)
    (e : ∀ u y, Within u s → At w u y → (F u ↔ P y)) :
    s.part w.code F ↔ ∃ y, Sharp.Inside y x ∧ P y := by
  read_all [Span.part]
  constructor
  · rintro ⟨i,_,_,l,j,_,b,g,d⟩
    obtain ⟨y,f⟩ := at_exists w g (b.trans a.bound)
    have z : Within ⟨i,j⟩ s := ⟨l,b⟩
    exact ⟨y,a.part_of f z,(e _ y z f).mp d⟩
  · rintro ⟨y,t,b⟩
    obtain ⟨u,g,z⟩ := a.factor t
    exact ⟨u.start,z.le.trans z.cap,z.le.trans g.2,g.1,u.stop,z.cap,g.2,z.le,(e u y g z).mpr b⟩

theorem At.raw (a : At w s x) (l : i < size x) (d : m.X) :
    m.lang.nibble w.code (s.start+i) d ↔ Sharp.Digit (W h) x.raw i d := by
  have k : s.start+i < size w := (add_lt_add_left l _).trans_le (a.end_eq.le.trans a.bound)
  rw [digit_code k,← add h]
  exact a.sub.digits l

theorem At.nibble (a : At w s x) (l : i < size x) (d : m.X) :
    m.lang.nibble w.code (s.start+i) d ↔ m.lang.nibble x.code i d :=
  (a.raw l d).trans (digit_code l).symm

theorem At.letter (a : At w s x) (l : i < size x) (d : Tok) :
    m.lang.token w.code (s.start+i) d ↔ m.lang.token x.code i d := by
  rw [token,token,a.nibble l]

theorem At.one (w : Text h) (l : i < size w) (d : Tok) :
    m.lang.token w.code i d ↔ At w ⟨i,i+1⟩ (tag h d) := by
  rw [token_code l]
  exact ⟨fun p => ⟨p,congrArg (i+·) (st h d)⟩,At.sub⟩

theorem At.first (a : At w s x) (l : s.start < s.stop) (d : Tok) :
    s.first w.code d ↔ ∃ y, x = tag h d ⋄ y := by
  rw [Span.first,At.one w (l.trans_le a.bound)]
  constructor
  · intro g
    obtain ⟨z,y,e,k,_⟩ := a.cut (le_self_add : s.start ≤ s.start+1) (step l)
    exact ⟨y,by rw [e,k.unique g]⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨i,_,_,z,_⟩ := a.split
    have e : s.start+size (tag h d) = i := z.end_eq
    rw [st] at e
    rw [e]
    exact z

theorem At.tail {d : Tok} (a : At w s (tag h d ⋄ x)) : At w s.tail x := by
  obtain ⟨i,_,_,p,q⟩ := a.split
  have e : s.start+size (tag h d) = i := p.end_eq
  rw [st] at e
  rw [← e] at q
  exact q


end
end Rank.Print

