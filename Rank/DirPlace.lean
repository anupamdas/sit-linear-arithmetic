import Rank.RawPlace

/-!
# The actual counter tapes are present, including the full occupied lookup table
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


namespace Landscape
variable {V} (d : V.Landscape J)
include d

theorem level (b : m.R.len x ≤ 32*J.total)
    (u : ∀ i, i < 32*J.total → Sharp.Bit m.R x i →
      Near (reload (J.region w) y f) J.page i) :
    V.present (d.grid P) x := by
  refine Face.directory (d.cap b) ?_
  intro i h
  obtain ⟨_,⟨_,⟨k,rfl⟩⟩,l,t⟩ := u i ((bit_limit h).trans_le b) h
  rw [place,base] at l t
  have a : 32*0+8*(k*J.page) ≤ i := l
  have g : i < 32*0+8*(k*J.page)+(J.logsize+3) := by rw [Engine.width] at t; exact t
  rw [mul_zero,zero_add] at a g
  have a' := V.ve.mpr a
  have g' := V.vt.mpr g
  simp only [V.times,V.plus,V.num] at a' g'
  exact ⟨_,V.int k,a',g'⟩

omit d in
theorem tier_stop (w : Text h) (y : m.X) (f : ℕ → m.X) :
    (reload (J.region w) y f).stop=32*J.total := by
  rw [Engine.stop]
  exact congrArg ((32:m.X)*·) (zero_add J.total)

theorem small_page (g : Block w (reload (J.region w) y f))
    (l : m.R.len ((reload (J.region w) y f).pages c) ≤ 32*J.total) :
    V.present (d.grid P) ((reload (J.region w) y f).pages c) := by
  refine d.level (w := w) (y := y) (f := f) l ?_
  intro i v z
  rw [← tier_stop (J := J) w y f] at v
  exact page_bit g rfl v z

theorem small_group (p : J.Issued B w) (g : Block w (reload (J.region w) y f))
    (l : m.R.len ((reload (J.region w) y f).groups c) ≤ 32*J.total) :
    V.present (d.grid P) ((reload (J.region w) y f).groups c) := by
  refine d.level (w := w) (y := y) (f := f) l ?_
  intro i v z
  rw [← tier_stop (J := J) w y f] at v
  exact group_bit g rfl (p.concentrated y f) v z

theorem small_table (p : J.Issued B w) (q : B ∈ P) (g : Block w (reload (J.region w) y f))
    (l : m.R.len ((reload (J.region w) y f).table c) ≤ 32*J.total) :
    V.present (d.grid P) ((reload (J.region w) y f).table c) := by
  let r := reload (J.region w) y f
  have e : r.base=0 := by rw [base,show r.b=0 from rfl,mul_zero]
  refine Face.table (d.atlas P) (V.int r.localWidth) (V.nn _) (d.cap l) ?_
  intro i b
  have t : i < r.stop := (bit_limit b).trans_le (l.trans (tier_stop (J := J) w y f).ge)
  obtain ⟨_,a⟩ := (g.setup.tableOK.mp (counters_iff.mp (g.good c)).1).2 i
    (by rw [e]; exact Engine.nn _) t b
  obtain ⟨j,_,k,_,p',z,u,ul,l',h'⟩ := (g.setup.inRow i).mp a
  obtain ⟨T,s,t'⟩ := V.to_trail g.setup d.unlimited z
  obtain ⟨v,m'⟩ := g.setup.piece_iff.mp p'
  have eq : V.Sample J T B w j := ⟨d.ready,p,v,m',s⟩
  refine ⟨T,⟨B,q,w,j,eq⟩,?_,V.val u,V.int _,V.nn _,?_,?_,?_⟩
  · rw [s.1]; exact (V.dimensions_m g.setup).width
  · rw [s.1,V.ve]; exact ul
  · have b' := V.ve.mpr l'
    rw [address,e,zero_add,V.times,V.lift_pair] at b'
    rw [t']; exact b'
  · have b' := V.vt.mpr h'
    rw [address,e,zero_add,V.plus,V.times,V.lift_pair] at b'
    rw [t']; exact b'

end Landscape


end
end Rank.Face

