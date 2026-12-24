import SIT.FragModalGuarded

/-!
# Transport across expansion, including dependent word data

The functional expansion gives back the original bundle, including its
standard numeral embedding and operations on the entire domain.
Consequently proof properties can depend on the model itself.
-/
namespace SIT.FragPresentation.Modal
open Semantics FragBuss FragModal FragCheck.GuardBridge

private theorem standard_eq {D : Type} {M : Str D} (r s : Standard M) : r = s := by
  have e : r.emb = s.emb := by
    funext n
    induction n with
    | zero => exact (s.zero _).mp ((r.zero _).mpr rfl)
    | succ n ih =>
      apply (s.succ n _).mp
      rw [← ih]
      exact (r.succ n _).mpr rfl
  cases r
  cases s
  cases e
  rfl

theorem ring_eq {D : Type} {M : Str D} (r s : RingOps M) : r = s := by
  have e := standard_eq r.toStandard s.toStandard
  have a : r.addFn = s.addFn := by
    funext x y
    exact (r.add_iff x y _).mp ((s.add_iff x y _).mpr rfl)
  have b : r.mulFn = s.mulFn := by
    funext x y
    exact (r.mul_iff x y _).mp ((s.mul_iff x y _).mpr rfl)
  cases r
  cases s
  cases e
  cases a
  cases b
  rfl

variable {L : Fm} {i : Nat}

theorem transfer (hL : Clean L) (F : Model (theory L hL.wf i) → Prop)
    (v : ∀ {D : Type} {R : Ops D} (H : R.Models i) (hl : Means R L), F (model H hL hl)) :
    ∀ m, F m := by
  rintro ⟨D,M,r,hb,hi⟩
  obtain ⟨R,H,e,hl⟩ := expand_full (i := i) hL ⟨D,M,r,hb,hi⟩
  change Ops D at R
  change R.graphs = M at e
  subst M
  rw [ring_eq r H.ring]
  exact v H hl

end SIT.FragPresentation.Modal
