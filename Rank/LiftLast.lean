import Rank.LiftKeys

/-!
# The trailing piece really reads the entire exported suffix
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {T : Trail A} {l o d : m.X}


open Blocks.Rank
variable {V}

include V in
theorem cast_dig {d e : Digit} (a : (d.val : m.X) = (e.val : m.X)) : d = e := by
  apply Fin.ext
  have eq := congrArg V.val a
  rw [V.vn,V.vn] at eq
  exact Nat.cast_injective eq

theorem Tracks.pad (g : V.Tracks r i T) (p : Setup r) (f : r.fill i n)
    (a : n ≤ j) (b : j < r.h) : T.d (V.val j) = tick := by
  apply cast_dig (V := V)
  exact p.recent_unique (g.2 _ b) ((p.recent_iff f).mpr
    ⟨by exact Engine.nn _,.inl ⟨a,rfl⟩⟩)

theorem Tracks.nibble (g : V.Tracks r i T) (p : Setup r) (f : r.fill i n)
    (k : j < n) (b : l+j+1 = r.b+(i+n)) :
    m.lang.nibble r.p l ((T.d (V.val j)).val : m.X) := by
  obtain ⟨_,w|⟨u,_,v,e⟩⟩ := (p.recent_iff f).mp (g.2 j (k.trans_le (filled f).1))
  · exact (k w.1).elim
  rwa [show l = r.b+(i+u) by counting]

theorem Tracks.bar (g : V.Tracks r i T) (p : Setup r) (f : r.fill i n)
    (k : j < n) (b : l+j+1 = r.b+(i+n)) (z : r.p=w.code) :
    T.d (V.val j) = Blocks.Plain.sep ↔ Bar w l := by
  have t := g.nibble p f k b
  rw [z] at t
  rw [Bar,token]
  constructor
  · intro e; rw [e] at t; exact t
  · exact fun h => cast_dig (V := V) (nibble_unique t h)

theorem Tracks.finish (g : V.Tracks r i T) (p : Block w r) (f : r.fill i n)
    (np : 0 < n) (e : i+n = r.m)
    (d : RangeLine w s) (x : At w s v) (q : s.stop+1 = r.top) :
    Last T (V.val v.code) (V.val (size v)) (V.val n) := by
  have last : s.stop+1 = r.b+(i+n) := by rw [e,q,top]
  have len := x.end_eq
  refine ⟨V.int _,V.nn _,V.int _,?_,?_,?_,?_,V.lift_sentinel v,?_⟩
  · rw [← V.vz]
    exact (g.bar p.setup f np (by rw [add_zero]; exact last) p.eq).mpr d.ends
  · intro k z b t
    obtain ⟨j,rfl⟩ := V.full _ z ((V.nn _).trans b)
    rw [g.1] at t
    exact g.pad p.setup f (V.ve.mp b) (V.vt.mp t)
  · intro k z b t a
    obtain ⟨j,rfl⟩ := V.full _ z b.le
    rw [V.vpos] at b
    rw [V.ve] at t
    rw [V.vt] at a
    obtain ⟨l,u⟩ := diff (show j ≤ s.stop by counting [Engine.nn s.start])
    exact fun h => d.clean l (by counting) (by counting)
      ((g.bar p.setup f a (by counting) p.eq).mp h)
  · intro a
    rw [← V.vo,← V.plus,V.vt] at a
    rw [← V.vo,← V.plus]
    rcases d.begins with z|⟨l,b,h⟩
    · exfalso; counting [Engine.nn r.b,Engine.nn i]
    exact (g.bar p.setup f a (by counting) p.eq).mpr h
  intro k z b t a
  obtain ⟨j,rfl⟩ := V.full _ z b
  rw [V.vt] at t
  rw [← V.vo,← V.plus,V.vt] at a
  obtain ⟨l,u⟩ := diff (step t)
  have f' := g.nibble p.setup f a (l := s.start+l) (by counting)
  rw [p.eq,x.nibble (by counting [Engine.nn j])] at f'
  have y := congrArg V.val u
  rw [V.plus,V.plus,V.vo] at y
  rw [show V.val (size v)-1-V.val j = V.val l by linarith,V.lift_nibble f',V.vn,V.plus,V.vo]


end
end Rank.Face

