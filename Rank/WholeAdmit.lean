import Rank.Admission
import Rank.WholeExact

/-!
# Submission of aligned ordinary proofs to the literal relational formula
-/

namespace Rank.Face

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Print
open scoped SIT.Sharp
noncomputable section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {A : Binary K} {G : Grid A} {m : Engine} (V : Face A m.R) {i j k n a b x y z e t : m.X} {r : m.Page} {h : m.Upper} {w v u : Text h} {s q : m.Pos} {P F : List Fm} {J : Sheet m} {T T' : Trail A} {B C : Fm} {l o : m.X} {δ : Tok} {D : ℕ} {U : Theory} {c : Channel} {R : Rating h U} {I : m.Source} {f : ℕ → m.X}


namespace Landscape
variable {V} (d : V.Landscape J)
include d

theorem admit_flat (p : J.Issued B w) (q : B ∈ P) :
    (V.domain (d.grid P)).ops.graphs.Valid (Flat.box .pind B) := by
  let x := (W h).R.word (word B)
  obtain ⟨s,b⟩ := get_last p.proof
  have z : m.R.len 0 ≤ size w := by rw [lzero]; exact Engine.nn _
  obtain ⟨u⟩ := (halfRating h).ideal w
  let r := J.region w
  have sr : Setup r := d.ready.setup p.len
  have top : r.top=size w := (zero_add J.total).trans p.len.symm
  have good : Good (halfRating h) w := p.proof.1
  have cl : Engine.Clean r := p.legal.interval rfl top.le
  obtain ⟨D,l,e⟩ := sr.directory cl h
  rw [top] at l
  obtain ⟨σ,v,o⟩ := make_assignment w x.code D u z l
  let I : m.Source := onValues .pind m.R σ
  have hp : I.p=w.code := v.1 0 (by omega)
  have ha : I.a=x.code := v.1 1 (by omega)
  obtain ⟨m',a,t⟩ := assigned (I := I) 0 D u o
  let r' := reload r I.a I.tapes
  have g : r'.toInput=I := by
    change Input.mk w.code I.a I.tapes = I
    rw [← hp]
    rfl
  have k : D.loaded r'.toInput := g.symm ▸ a
  have blk : Block w r' :=
    ⟨sr.reload_ok I.a I.tapes,rfl,cl,e I.a I.tapes k⟩
  have all := d.assignment p q blk D l k (x := 0) (V.domain (d.grid P)).zero u v o
  intro τ
  apply (Flat.box_in_domain .pind _ V.theory.toBasic
    (V.printed_length _) (V.lengths _) B τ).mpr
  refine ⟨w.code,dropMask σ,d.raw p,?_,?_,?_⟩
  · intro j
    rw [dropMask]
    split <;> exact all _
  · rw [show x.code = _ from V.word_standard h B] at v
    exact shrinkVars v
  · rw [noMask (U := .pind) (σ := σ) m']
    exact whole_submit good b hp ha (limits (by rw [m']; exact z) D u l a t) r' g blk rfl top u t

end Landscape


end
end Rank.Face


