import Rank.Samples

/-!
# Agreement of a standard prefix fixes each source table key
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o d : m.X} {δ : Tok} {D : ℕ}


open Blocks.Rank

theorem same_completion (e : T.h = T'.h)
    (d : ∀ k, A.Z k → 0 ≤ k → k < T.h → T.d k = T'.d k) : T.final = T'.final := by
  have u : Expression A.fl A.P (fun i => |T.val i-T'.val i|) :=
    ((A.record T.t).sub (A.record T'.t)).mag
  unfold Trail.final
  rw [← e,← sub_eq_zero,← abs_nonpos_iff]
  apply A.induction u (.val 0) A.zero T.hz le_rfl T.deep.pos.le
  · rw [T.v0,T'.v0,sub_self,abs_zero]
  intro j z l g q
  have t : T.val j=T'.val j := sub_eq_zero.mp (abs_nonpos_iff.mp q)
  rw [T.next z l g,T'.next z l (g.trans_eq e),t,d j z l g,sub_self,abs_zero]

theorem agree_digit (g : T.seed D=T'.seed D)
    {k : K} (z : A.Z k) (b : 0 ≤ k) (l : k < D) : T.d k = T'.d k := by
  obtain ⟨j,_,rfl⟩ := A.small_integer z b l.le
  have j' := Nat.cast_lt.mp l
  exact Option.some.inj ((T.seed_digit j').symm.trans
    ((congrArg (fun a => a[j]?) g).trans (T'.seed_digit j')))

namespace Sample
variable {V} (a : V.Sample J T B w i) (b : V.Sample J T' C v j)
include a b

theorem fixed (p : i=0) (q : j=0) (l : k < J.part) : T.d (V.val k) = T'.d (V.val k) := by
  obtain ⟨u,g⟩ := diff (step l)
  have f : u < J.part := by counting [Engine.nn k]
  exact (a.reads l (by counting) (a.issued.fixed u f)).trans
    (b.reads l (by counting) (b.issued.fixed u f)).symm

theorem uniform (g : T.seed J.depth=T'.seed J.depth) : T.final=T'.final := by
  refine same_completion (a.length.trans b.length.symm) ?_
  intro x z t l
  rcases lt_or_ge x (J.depth:K) with c|c
  · exact agree_digit g z t c
  have u := a.sheet.depth_pos
  have e : T.d 0=T'.d 0 :=
    Option.some.inj ((T.seed_zero u).symm.trans
      ((congrArg (fun a => a[0]?) g).trans (T'.seed_zero u)))
  have ij : i=0 ↔ j=0 := by rw [← a.first_iff,← b.first_iff,e]
  obtain ⟨j',rfl⟩ := V.full _ z t
  rw [a.length,V.vt] at l
  have c' : (J.depth:m.X) ≤ j' := V.ve.mp (by rw [V.vn]; exact c)
  by_cases p : i=0
  · exact a.fixed b p (ij.mp p) l
  exact (a.tail p c' l).trans (b.tail (mt ij.mpr p) c' l).symm

end Sample


end
end Rank.Face

