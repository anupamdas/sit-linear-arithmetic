import SIT.Transport
import SIT.Reduction

/-!
# Induction carrying a bounded witness in H

0 is the stage, 1 the previous stage, 3 the input proof number, 6 the
partial output and 7 the bound. The intended stage counter runs to the
input code, with idle transitions after the replay is complete. Only the
matrix of the witness invariant has to be syntactically bounded.
-/
namespace SIT.Iteration
open Form Internal Transport
variable {b : List Fm} {A B : Fm} {x : Nat}

theorem genUnder (vac : Provable b (imp A (all x A))) (h : Provable b (imp A B)) :
    Provable b (imp A (all x B)) :=
  let d := HProp.hilbertModal b Empty
  d.chain vac (d.allMono h x)

def z : Fm := atom (.zero 0)
def succ : Fm := atom (.succ 1 0)

/-- Four local arithmetic proofs required of a concrete witness relation.
    In step a single arbitrary witness at the previous stage is given. -/
structure Stages (b : List Fm) (input output : Fm) where
  guard : Fm
  matrix : Fm
  bounded : matrix.bounded = true
  fresh : 1 ∉ matrix.vars
  guardWF : guard.WF
  guard0 : guard.Fresh 0
  guard1 : guard.Fresh 1
  guard6 : guard.Fresh 6
  setup : Provable b (imp input (ex 7 guard))
  initial : Provable b (imp guard (imp z (ex 6 (point 6 7 matrix))))
  step : Provable b (imp (atOne (point 6 7 matrix))
    (imp guard (imp succ (ex 6 (point 6 7 matrix)))))
  done : Provable b (imp (point 6 7 matrix)
    (imp (Form.eq 0 3) (imp guard output)))

namespace Stages
variable (s : Stages b A B)

abbrev inv := within 6 7 s.matrix

theorem isBounded : s.inv.bounded = true := by
  simp [inv, within, Form.bounded, s.bounded]

theorem isFresh : 1 ∉ s.inv.vars := by
  simp [inv, within, vars, s.fresh]

theorem initialStage : Provable b (imp s.guard (start s.inv)) := by
  let d := HProp.hilbert b Empty
  exact genUnder (.vac_of_fresh s.guardWF s.guard0)
    (d.chain s.initial (d.post introWithin z))

theorem extendStage : Provable b (imp s.guard (advance s.inv)) := by
  let d := HProp.hilbertModal b Empty
  have g0 := Provable.vac_of_fresh (b := b) s.guardWF s.guard0
  have g1 := Provable.vac_of_fresh (b := b) s.guardWF s.guard1
  have g6 := Provable.vac_of_fresh (b := b) s.guardWF s.guard6
  have v6 : Provable b (imp s.inv (all 6 s.inv)) :=
    .vac_of_fresh (Form.bounded_wf s.isBounded) (by simp [inv,within,Fresh])
  have sv : Provable b (imp succ (all 6 succ)) :=
    .ax (.atomVac _ 6 (by simp [Atom.vars]))
  have single : Provable b (imp (atOne (point 6 7 s.matrix))
      (imp s.guard (imp succ s.inv))) :=
    d.chain s.step (d.post (d.post introWithin succ) s.guard)
  have many := eliminate single (d.vac_imp g6 (d.vac_imp sv v6))
  have h := d.swap (d.chain (transport (Form.bounded_wf s.bounded) s.fresh) many)
  have v0 : Provable b (imp (atOne s.inv) (all 0 (atOne s.inv))) :=
    d.four 0 _
  have h0 := d.chain (genUnder g0 h) (d.dist 0 (atOne s.inv) (imp succ s.inv))
  exact genUnder g1 (d.chain h0 (d.pre v0 _))

theorem lastStage (bw : B.WF) (bf : ∀ i, B.Fresh i) :
    Provable b (imp s.guard (imp (all 0 s.inv) B)) := by
  let d := HProp.hilbertModal b Empty
  have g0 := Provable.vac_of_fresh (b := b) s.guardWF s.guard0
  have g6 := Provable.vac_of_fresh (b := b) s.guardWF s.guard6
  have b0 := Provable.vac_of_fresh (b := b) bw (bf 0)
  have b6 := Provable.vac_of_fresh (b := b) bw (bf 6)
  have e6 : Provable (P := Empty) b (imp (Form.eq 0 3) (all 6 (Form.eq 0 3))) :=
    .ax (.atomVac _ _ (by simp [Atom.vars]))
  have finish := eliminate s.done (d.vac_imp e6 (d.vac_imp g6 b6))
  have atEnd := d.chain (d.t 0 s.inv) (d.chain witness finish)
  have free := d.vac_imp (d.four 0 s.inv) (d.vac_imp g0 b0)
  exact d.swap ((eliminate (d.swap atEnd) free).mp (.ax (.den 0 3 (by decide))))

def loop (s : Stages b A B) (bw : B.WF) (bf : ∀ i, B.Fresh i) : Loop b A B where
  t := 7
  guard := s.guard
  invariant := s.inv
  bounded := s.isBounded
  fresh := s.isFresh
  free := bf 7
  wf := bw
  setup := s.setup
  zero := s.initialStage
  next := s.extendStage
  finish := s.lastStage bw bf

end Stages

open Reduction Arithmetic

/-- Conditional reduction to the arithmetic proofs specified in Stages,
    together with the three representation and composition obligations. -/
theorem internal_sit (s : Presentation)
    (literals : s.Reflects) (graph : s.RepresentsDiagonal) (combine : s.Combines)
    (stages : Stages base (s.input s.G) (s.box (s.box s.G))) :
    Provable base (imp (s.box s.Con) (s.box bot)) :=
  let wf := s.wellFormed.box (s.box s.G)
  s.internal_sit literals graph combine (stages.loop wf.1 wf.2)

end SIT.Iteration
