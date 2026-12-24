import SIT.FragModalGuarded
import SIT.LiftEnd

/-!
# A semantic certificate for the last block

The literal lift used for H is the same template at every level.
A proof of its final implication needs only the truth of the last
description at the correct standard code. No separate reflection
or uniqueness assumption on the checker is required for this step.
-/
namespace SIT.FragModal.Replay
open Semantics Words Form Graph Fixed UniformB
variable {T : Theory} {t : Test} {E A : Fm}

def liftPattern (t : Test) : Form Unit :=
  all 0 (imp (hole () 0) (provAt t).embed)

def Denotes (T : Theory) (E A : Fm) :=
  E.WF ∧ ∀ (m : Model T) (σ : Val m.D), σ 0 = m.R.emb (code A) → m.M.sat σ E

theorem Denotes.numeral (T : Theory) (A : Fm) : Denotes T (Numeral.num 0 (code A)) A :=
  ⟨Numeral.wf _ _,fun m σ => (m.R.toStandard.num_iff σ 0 _).mpr⟩

theorem Denotes.tail (h : Denotes T E A) (t : Test) :
    T.Proves (imp (star t E) ((withChecker t).box A)) := by
  refine (proves_iff T (A := imp (star t E) ((withChecker t).box A)) ⟨star_wf t h.1,((withChecker t).wellFormed.box _).1⟩).mpr ?_
  intro m σ
  rw [Str.sat,sat_box m.R.toStandard]
  intro lift
  let a := m.R.emb (code A)
  have pr : m.M.sat (set σ 0 a) (provAt t) := lift a (h.2 m _ (set_self _ _ _))
  have ex : m.M.sat (set (set σ 0 a) 2 a) (Form.ex 3 t.check) := pr a rfl
  obtain ⟨p,hp⟩ := (m.M.sat_ex _ _ _).mp ex
  exact ⟨p,_,rfl,rfl,hp⟩

theorem Plan.fill_star {P : Plan} (shape : P.lift = liftPattern t)
    {D : Type} {R : FragBuss.Ops D} (H : R.Models 1) (E : Fm) :
    P.fill H (H.ring.word (word E)) = H.ring.word (word (star t E)) := by
  unfold Plan.fill
  rw [shape,liftPattern,Model.print,Model.print,Model.print,Model.print_embed]
  simp only [star,word]
  change _ = H.ring.word ([.all] ++ (varWord 0 ++ ([.imp] ++ (word E ++ word (provAt t)))))
  simp only [FragWord.word_append H.ring (H.ind.weak (Nat.le_refl 1))]
  rfl

end SIT.FragModal.Replay

namespace SIT.FragPresentation.Modal
open FragModal.Replay Fixed Semantics Graph Form Words
variable {L E A : Fm} {i : Nat} {hL : Clean L} {hi : 1 ≤ i} {t : Test}
    {P : Plan} {kit : List (Rule (pos hL.wf hi))}

theorem polynomial_of_description (reads : Reads hL hi t)
    (data : Data hL hi P kit A (UniformB.star t E))
    (h : Denotes (theory L hL.wf i) E A) :
    ∃ d, (theory L hL.wf i).Proves (UniformB.replaySentence t A d) :=
  polynomial reads data (h.tail t)

theorem sit_of_description (reads : Reads hL hi t)
    (data : Data hL hi P kit (withChecker t).G (UniformB.star t E))
    (h : Denotes (theory L hL.wf i) E (withChecker t).G) :
    (theory L hL.wf i).Proves
      (imp (withChecker t).Con (neg ((withChecker t).box (withChecker t).Con))) :=
  sit reads data (h.tail t)

end SIT.FragPresentation.Modal
