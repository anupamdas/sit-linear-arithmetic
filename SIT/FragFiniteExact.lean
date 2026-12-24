import SIT.FragFiniteNat

/-!
# The equivalence between internal SIT and D3 at the fixed point

For the guarded fragments the particular D3 instance is necessary as
well as sufficient for provability of SIT. Internally D3 at G is
equivalent to the implication from consistency to G. The equivalence
with provability of SIT is at the level of theorems, since the proof
in the forward direction uses necessitation on a derived theorem.
-/
namespace SIT.FragModal.Exact
open Fixed Form Semantics
variable {T : Theory} {t : Graph.Test}
  (dOne : ∀ {a : Fm}, T.Proves a → T.Proves ((withChecker t).box a))
  (dTwo : ∀ a b : Fm, T.Proves (imp ((withChecker t).box (imp a b))
    (imp ((withChecker t).box a) ((withChecker t).box b))))

private theorem explode (T : Theory) {a : Fm} (h : a.WF) :
    T.Proves (imp bot a) := by
  refine (proves_iff _ ?_).mpr ?_
  · exact ⟨trivial,h⟩
  exact fun _ _ hf => (hf (fun _ => rfl)).elim

include dOne dTwo

theorem box_map {a b : Fm} (h : T.Proves (imp a b)) :
    T.Proves (imp ((withChecker t).box a) ((withChecker t).box b)) :=
  (dTwo a b).mp (dOne h)

theorem G_to_Con : T.Proves (imp (withChecker t).G (withChecker t).Con) := by
  have wf := (withChecker t).wellFormed
  have e := box_map dOne dTwo (explode T wf.fixed.1)
  refine (proves_iff _ ?_).mpr ?_
  · exact ⟨wf.fixed.1,(wf.box bot).1⟩
  intro m σ hg hb
  have b := (FragCalc.sound m.hb m.hi e σ : m.M.sat σ ((withChecker t).box bot) →
      m.M.sat σ ((withChecker t).box (withChecker t).G)) hb
  exact (sat_fixed m.R.toStandard t σ).mp hg
    ((sat_box m.R.toStandard t _ σ).mp b)

theorem sit_to_Con_G :
    T.Proves (imp (SITFormula t) (imp (withChecker t).Con (withChecker t).G)) := by
  have wf := (withChecker t).wellFormed
  have hw : (withChecker t).Con.WF := (wf.box bot).1
  have e := box_map dOne dTwo (G_to_Con dOne dTwo)
  refine (proves_iff _ ?_).mpr ?_
  · exact ⟨⟨hw,(wf.box _).1⟩,hw,wf.fixed.1⟩
  intro m σ s hc
  apply (sat_fixed m.R.toStandard t σ).mpr
  intro b
  exact s hc ((FragCalc.sound m.hb m.hi e σ : m.M.sat σ ((withChecker t).box (withChecker t).G) →
    m.M.sat σ ((withChecker t).box (withChecker t).Con)) ((sat_box m.R.toStandard t _ σ).mpr b))

theorem d3G_equiv :
    T.Proves (iff (imp ((withChecker t).box (withChecker t).G) ((withChecker t).box ((withChecker t).box (withChecker t).G))) (imp (withChecker t).Con (withChecker t).G)) := by
  have wf := (withChecker t).wellFormed
  have fwd : T.Proves (imp (withChecker t).G (imp ((withChecker t).box (withChecker t).G) bot)) :=
    (FragCalc.Provable.ax (.iL _ _)).mp (fixed_point T t)
  have dist := FragModal.basis T |>.chain (box_map dOne dTwo fwd) (dTwo ((withChecker t).box (withChecker t).G) bot)
  have e := box_map dOne dTwo (explode T (wf.box (withChecker t).G).1)
  refine (proves_iff _ ?_).mpr ?_
  · exact ⟨⟨(wf.box _).1,(wf.box _).1⟩,(wf.box bot).1,wf.fixed.1⟩
  intro m σ
  have hg : m.M.sat σ (withChecker t).G ↔ ¬m.M.sat σ ((withChecker t).box (withChecker t).G) :=
    (sat_fixed m.R.toStandard t σ).trans
      (not_congr (sat_box m.R.toStandard t _ σ).symm)
  have contra : m.M.sat σ ((withChecker t).box (withChecker t).G) → m.M.sat σ ((withChecker t).box ((withChecker t).box (withChecker t).G)) →
      m.M.sat σ ((withChecker t).box bot) := FragCalc.sound m.hb m.hi dist σ
  have ub : m.M.sat σ ((withChecker t).box bot) → m.M.sat σ ((withChecker t).box ((withChecker t).box (withChecker t).G)) :=
    FragCalc.sound m.hb m.hi e σ
  constructor
  · intro d3 con
    exact hg.mpr (fun b => con (contra b (d3 b)))
  · intro c b
    exact ub (Classical.byContradiction (fun hn => hg.mp (c hn) b))

end SIT.FragModal.Exact

namespace SIT.FragPositive
open Form
variable {i : Nat} (hi : 1 ≤ i)
include hi

theorem G_to_Con : (T i).Proves (imp (G i) (Con i)) :=
  FragModal.Exact.G_to_Con (T := T i) (t := checker i) (d1 hi) (d2 hi)

theorem sit_to_Con_G :
    (T i).Proves (imp (SITFormula (checker i)) (imp (Con i) (G i))) :=
  FragModal.Exact.sit_to_Con_G (T := T i) (t := checker i) (d1 hi) (d2 hi)

theorem d3G_equiv :
    (T i).Proves (iff (imp (box i (G i)) (box i (box i (G i)))) (imp (Con i) (G i))) :=
  FragModal.Exact.d3G_equiv (T := T i) (t := checker i) (d1 hi) (d2 hi)

theorem sit_iff_d3G :
    (T i).Proves (SITFormula (checker i)) ↔
      (T i).Proves (imp (box i (G i)) (box i (box i (G i)))) := by
  refine ⟨fun h => ?_,sit_of_d3 hi⟩
  exact ((FragCalc.Provable.ax (.iR _ _)).mp (d3G_equiv hi)).mp ((sit_to_Con_G hi).mp h)

theorem sit_iff_Con_G :
    (T i).Proves (SITFormula (checker i)) ↔ (T i).Proves (imp (Con i) (G i)) := by
  rw [sit_iff_d3G hi]
  exact ⟨fun d => ((FragCalc.Provable.ax (.iL _ _)).mp (d3G_equiv hi)).mp d,
    fun c => ((FragCalc.Provable.ax (.iR _ _)).mp (d3G_equiv hi)).mp c⟩

end SIT.FragPositive
