import Rank.MarkedBits

/-!
# Raw words, segment marks and rank states lie in the sparse domain
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


namespace Landscape
variable {V} (d : V.Landscape J)
include d

theorem cap (g : m.R.len x ≤ 32*J.total) :
    V.small (d.grid P) (m.R.len x) :=
  ⟨32,by rw [Nat.cast_ofNat]; have y := V.ve.mpr g
         rw [V.times,V.num] at y; exact y⟩

theorem mark (p : J.Issued B w) (g : m.R.len x ≤ size w)
    (a : ∀ j, j < size w → (Sharp.Bit m.R x j ↔ j=i)) :
    V.present (d.grid P) x := by
  apply shifted_lattice (d.cap (by rw [p.len] at g; counting [Engine.nn J.total]))
    (Modest.zero _) (V.val i)
  intro j l
  have eq := (a _ ((bit_limit l).trans_le g)).mp l
  subst j
  exact ⟨0,A.zero,by simp⟩

theorem raw (p : J.Issued B w) : V.present (d.grid P) w.code := by
  have z : m.R.len w.code ≤ 32*J.total := by rw [word_len,p.len]; counting [d.ready.big]
  refine lattice (d.cap z) (s := 4*V.val J.logsize) ⟨4,by rw [Nat.cast_ofNat]; exact le_refl _⟩ ?_
  have y := V.ve.mpr (d.ready.key.le (lpos (by counting [d.ready.big])))
  intro i b
  change ∃ k, A.Z k ∧ |V.val i-k*V.val J.page| ≤ _
  rcases raw_bit w b with l|⟨k,g,x,t,f⟩
  · obtain ⟨_,⟨k,rfl⟩,e⟩ := d.ready.phase
    have q := A.zmul 4 (V.int k)
    rw [Nat.cast_ofNat] at q
    refine ⟨_,q,?_⟩
    rw [l,p.len,← e,V.times,V.num,V.plus,V.times]
    exact abs_le.mpr ⟨by linarith [V.nn J.part],by linarith⟩
  rw [p.len] at g
  obtain ⟨_,⟨j,rfl⟩,a,r,_⟩ := p.site k g f
  have u := V.ve.mpr ((mul_le_mul_of_nonneg_left a (Engine.nn 4)).trans x)
  have v := V.vt.mpr (t.trans_le (mul_le_mul_of_nonneg_left (step r) (Engine.nn _)))
  have q := A.zmul 4 (V.int j)
  rw [Nat.cast_ofNat] at q
  rw [V.times,V.num,V.times] at u
  rw [V.times,V.num,V.plus,V.times] at v
  exact ⟨_,q,abs_le.mpr ⟨by linarith [d.low],by linarith⟩⟩

theorem flags (p : J.Issued B w) (g : Block w r) (u : Ideal R w)
    (e : Bool) (j : ℕ) (l : j ≤ U.level) : V.present (d.grid P) (u.tape e j) := by
  have z := u.bound e j
  rw [p.len] at z
  refine lattice (d.cap (by counting [Engine.nn J.total])) (Modest.base _) ?_
  intro i b
  obtain ⟨a,y⟩ := head_bit u g e l b
  rw [p.len] at a
  obtain ⟨_,⟨k,rfl⟩,x,c,_⟩ := p.site i a y
  have q := V.ve.mpr x
  have t := V.vt.mpr c
  rw [V.times] at q
  rw [V.plus,V.times] at t
  refine ⟨_,V.int k,?_⟩
  change |V.val i - V.val k*V.val J.page| ≤ V.val J.logsize
  exact abs_le.mpr ⟨by linarith [d.low],
    by linarith [V.ve.mpr (d.ready.key.le (lpos (by counting [d.ready.big])))]⟩

end Landscape


end
end Rank.Face

