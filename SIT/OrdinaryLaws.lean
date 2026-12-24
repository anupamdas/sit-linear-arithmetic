import SIT.OrdinaryChecker
import SIT.TypedAnchor
import SIT.SchemaTyped

/-!
# Standard correctness and internal closure for the ordinary checker

Standard anchors are derived from the typed structural test. The
closure results below also hold for nonstandard words. In particular,
modus ponens uses the parser to recover the consequent as a formula.
-/
namespace SIT.OrdinaryH
open Semantics UniformB Form
open ModelSchema.Printed
open Param (Model)
open Scan.Grammar (counts)
open Arithmetic (base)
variable {m : Model} {a b v : m.R.Word}

theorem anchors (m : Model) : m.R.Anchors (labels m) := by
  apply ModelSchema.Anchors.labels
  apply MatrixScan.anchors
  exact fun e => counts.form_anchor e

theorem ax (h : (tests m).ax a) : Proves labels m a := counts.ax_proves m h

theorem gen (h : Proves labels m a) (hv : v.isName) :
    Proves labels m (allW m v a) := by
  have hf := (counts.formationLaws m).all hv h.form
  exact h.gen hv hf hf.1.1.clean rfl

theorem consequent (h : (tests m).form (impW m a b)) (ha : (tests m).form a) :
    (tests m).form b := by
  open Scan in
    have p : counts.form m (m.R.word [.imp] ⋄ a ⋄ b) := h
  have q : counts.form m a := ha
  obtain ⟨x,y,e,hx,z,t,ey,hz,ht⟩ :=
    (Scan.Grammar.Tallies.tag_form_iff .imp (by decide)).mp p
  have hx' : counts.form m x := hx
  obtain ⟨_,rfl⟩ := q.prefix hx' e
  have ht' : t = (m.R.stream m.ind).empty := ht
  rw [ey,ht',Scan.rightId]
  exact hz

theorem mp (hi : Proves labels m (impW m a b)) (ha : Proves labels m a) :
    Proves labels m b :=
  Proves.mp hi ha (consequent hi.form ha.form)

theorem accurate : Param.Accurate checker := reads.accurate anchors
theorem literal_checks : theory.Reflects := accurate.reflects
theorem combines : theory.Combines := (reads.closed anchors).combines

theorem d1 {A : Fm} (h : Provable base A) : Provable base (theory.box A) :=
  reads.d1 anchors h

theorem d2 (A B : Fm) :
    Provable base (imp (theory.box (imp A B)) (imp (theory.box A) (theory.box B))) :=
  reads.d2 anchors A B

theorem correct_box (A : Fm) (σ : Arithmetic.Val) :
    Arithmetic.sat σ (theory.box A) ↔ Provable base A :=
  theory.box_correct literal_checks A σ

theorem g_unprovable : ¬Provable base theory.G := by
  intro h
  exact Arithmetic.consistent (((theory.laws diagonal_graph).forward.mp h).mp (d1 h))

theorem sit_of_replay (h : WordReplay checker labels theory.G) :
    Provable base (imp theory.Con (neg (theory.box theory.Con))) :=
  reads.sit_of_replay anchors h

end SIT.OrdinaryH
