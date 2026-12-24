import Rank.Aligned

/-!
# Classifying every piece of a source by its first reversed digit
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o d : m.X} {δ : Tok} {D : ℕ}


open Blocks.Rank

structure Sample (J : Sheet m) (T : Trail A) (B : Fm) (w : Text h) (i : m.X) : Prop where
  sheet : J.Ready
  issued : J.Issued B w
  lt : i < J.total
  mult : Mult J.part i
  tracks : V.Tracks (J.region w) i T

namespace Sample
variable {V} (p : V.Sample J T B w i)
include p

theorem length : T.h = V.val J.part := p.tracks.1
theorem bound : i+J.part ≤ J.total := p.sheet.whole i p.mult p.lt

theorem reads (a : j < J.part) (b : l+j+1=i+J.part) (z : m.lang.token w.code l δ) :
    T.d (V.val j) = toDigit δ := by
  have f : (J.region w).fill i J.part := (fill_iff ..).mpr (min_eq_left p.bound)
  have eq : l+j+1=(J.region w).b+(i+J.part) := b.trans (zero_add _).symm
  have r := p.tracks.nibble (p.sheet.setup p.issued.len) f a eq
  exact cast_dig (V := V) (nibble_unique r ((token ..).mp z))

theorem initial (e : i = 0) : T.d 0 = toDigit .v := by
  obtain ⟨l,u⟩ := pred p.sheet.key.pos
  rw [← V.vz]
  exact p.reads p.sheet.key.pos (by rw [add_zero,e,zero_add,u]) (p.issued.first_stop _ u)

theorem final (e : i+J.part = J.total) : T.d 0 = Blocks.Plain.sep := by
  obtain ⟨s,z⟩ := get_last p.issued.proof
  rw [← V.vz]
  exact p.reads p.sheet.key.pos (l := s.stop)
    (by rw [add_zero,z.eq,p.issued.len,e]) z.line.ends

theorem base (b : i≠0) (e : i+J.part ≠ J.total) : T.d 0 = tick := by
  obtain ⟨l,u⟩ := pred p.sheet.key.pos
  have z : i+l+1=i+J.part := by rw [add_assoc,u]
  have y := p.issued.last_stop (i+l)
    ((lt_add_one _).trans_le (z.le.trans p.bound)) (by rw [z]; exact p.mult.next)
    (by rw [z]; intro h; exact b (add_right_cancel (h.trans (zero_add _).symm)))
    (by rw [z]; exact e)
  rw [← V.vz]
  exact p.reads p.sheet.key.pos (by rw [add_zero,z]) y

theorem first_iff : T.d 0 = toDigit .v ↔ i = 0 := by
  refine ⟨?_,p.initial⟩
  intro d
  by_contra l
  by_cases e : i+J.part = J.total
  · exact (by decide : Blocks.Plain.sep ≠ toDigit .v) ((p.final e).symm.trans d)
  exact (by decide : tick ≠ toDigit .v) ((p.base l e).symm.trans d)

theorem last_iff : T.d 0 = Blocks.Plain.sep ↔ i+J.part = J.total := by
  refine ⟨?_,p.final⟩
  intro d
  by_contra e
  by_cases l : i=0
  · exact (by decide : toDigit .v ≠ Blocks.Plain.sep) ((p.initial l).symm.trans d)
  exact (by decide : tick ≠ Blocks.Plain.sep) ((p.base l e).symm.trans d)

theorem tail (b : i ≠ 0) (l : (J.depth : m.X) ≤ j) (e : j < J.part) :
    T.d (V.val j) = tick := by
  obtain ⟨k,q⟩ := diff (step e)
  have eq : i+k+j+1 = i+J.part := by counting
  have g : i+k < i+J.part := by counting [Engine.nn j]
  have t : m.lang.token w.code (i+k) .tick := by
    by_contra t
    have y := (p.issued.zone p.sheet p.lt p.mult le_self_add g t).2.resolve_left b
    counting
  exact p.reads e eq t

end Sample


end
end Rank.Face

