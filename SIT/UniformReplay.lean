import SIT.UniformCheck
import SIT.ModelSound

/-!
# Exact replay criterion for the structurally interpreted checker

Completeness gives a Hilbert implication from the existence of a
transformation in every model. The converse follows by soundness.
The criterion is deliberately stated for whole proof words and
the very same test that occurs inside the box.
-/

namespace SIT.UniformB
open Semantics Words Graph Fixed Form
open Arithmetic (base)
open Param (Model Family)

def WordReplay (t : Test) (L : Family) (A : Fm) : Prop :=
  ∀ (m : Model) (p : m.R.Word),
    (m.R.stream m.ind).accept (L m) p (m.R.word (word A)) →
      Proves L m (m.R.word (word ((withChecker t).box A)))

def BoundedReplay (t : Test) (L : Family) (A : Fm) (d : Nat) : Prop :=
  ∀ (m : Model) (p : m.R.Word),
    (m.R.stream m.ind).accept (L m) p (m.R.word (word A)) →
      ∃ q : m.R.Word, m.M.le q.code (Scan.power m (m.R.addFn p.code (m.R.emb 2)) d) ∧
        (m.R.stream m.ind).accept (L m) q (m.R.word (word ((withChecker t).box A)))

variable {t : Test} {L : Family} {A : Fm} {d : Nat}

theorem BoundedReplay.replay (h : BoundedReplay t L A d) : WordReplay t L A := by
  intro m p hp
  obtain ⟨q,_,hq⟩ := h m p hp
  exact ⟨q,hq⟩

theorem Reads.d3_iff (h : Reads t L) (A : Fm) :
    Provable base (imp ((withChecker t).box A) ((withChecker t).box ((withChecker t).box A))) ↔
      WordReplay t L A := by
  constructor
  · intro d3 m p hp
    let σ := fun _ : Nat => m.R.emb 0
    exact (h.box m _ σ).mp (Str.sound m.R.models m.ind d3 σ ((h.box m _ σ).mpr ⟨p,hp⟩))
  · intro r
    have wf := (withChecker t).wellFormed
    refine Canon.complete ⟨(wf.box _).1,(wf.box _).1⟩ ?_
    intro D nd M hb hi σ hσ
    let m : Model := ⟨D,M,ringOps hb,hi⟩
    obtain ⟨p,hp⟩ := (h.box m _ σ).mp hσ
    exact (h.box m _ σ).mpr (r m p hp)

theorem Reads.sit_of_replay (h : Reads t L) (anchor : ∀ m : Model, m.R.Anchors (L m))
    (r : WordReplay t L (withChecker t).G) :
    Provable base (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con))) := by
  let s := withChecker t
  have laws := s.laws (diagonal t)
  have k := Reduction.Presentation.basis
  have positive := Modal.sit k bot s.box s.G (fun ha => h.d1 anchor ha) (h.d2 anchor)
    laws.forward laws.reverse ((h.d3_iff s.G).mpr r)
  have hc : Provable base (imp s.Con (imp (s.box bot) bot)) := .absurd _ _
  exact (Provable.cp _ _).mp (k.chain ((h.d2 anchor _ _).mp (h.d1 anchor hc)) positive)

end SIT.UniformB
