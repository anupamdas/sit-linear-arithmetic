import SIT.FragCheckMemoryUnique
import SIT.FragUBit

/-!
# Uniform bounded definition of the two-track evaluator

Here the same object language formula is used for every positive model.
The rank and locality proofs for that formula are the modelwise theorems
of the memory and fold modules.
-/
namespace SIT.FragU
open FragTable FragCheck

abbrev RuleFn (Γ : Ctx) := ∀ m, Γ.X m → Memory.Rule m

def CanRead (Γ : Ctx) (F : RuleFn Γ) :=
  ∀ {Δ : Ctx} {r : Proj Δ Γ}, Ext Δ Γ r →
    ∀ {j p n : Fn Δ}, Num Δ j → Num Δ p → Num Δ n →
    ∀ b, Pred Δ (fun m x => F m (r m x) b (j m x) (Memory.read m (p m x) (n m x)))

variable {Γ : Ctx} {t j p n : Fn Γ} {F : RuleFn Γ}

theorem trace_def (hf : CanRead Γ F) (ht : Num Γ t) (hj : Num Γ j)
    (hp : Num Γ p) (hn : Num Γ n) :
    Pred Γ (fun m x => Memory.Trace m (t m x) (F m x) (j m x) (p m x) (n m x)) := by
  refine (hp.len.le hj).and ((hn.len.le hj).and ?_)
  apply ht.len.each (F := fun m x k => ¬m.O.le (j m x) k →
    Memory.MatchAt m (F m x) (p m x) (n m x) k)
  intro Δ r e k hk
  have u := hp.lift e
  have v := hn.lift e
  exact ((hj.lift e).le hk).neg.imp
    (((u.bit hk).iff (hf e hk u v true)).and ((v.bit hk).iff (hf e hk u v false)))

theorem at_def (hf : CanRead Γ F) (ht : Num Γ t) (hj : Num Γ j) (b : Bool) :
    Pred Γ (fun m x => Memory.At m (t m x) (F m x) b (j m x)) := by
  have u := (ht.add ht).succ
  unfold Memory.At
  apply u.bind
  intro Δ r e p hp
  apply (u.lift e).bind
  intro Θ s d n hn
  have k := e.comp d
  apply (trace_def (F := fun m x => F m (r m (s m x)))
    (fun l => hf (k.comp l)) (ht.lift k) (ht.lift k).len (hp.lift d) hn).and
  cases b
  · exact hn.bit (hj.lift k)
  · exact (hp.lift d).bit (hj.lift k)

end SIT.FragU
