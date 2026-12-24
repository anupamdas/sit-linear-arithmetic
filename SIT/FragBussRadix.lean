import SIT.FragBussPower
import SIT.FragLengthRadix

/-!
# The exact word-code domain is sharply bounded

The existing Radix test in the ordinary proof representation insists
on absence of nontrivial odd factors and a residue of one modulo 15.
For every model of every positive fragment, those scales are precisely
the binary length jumps at positions 4j. The domain of ordinary word
codes then has a sharply bounded test in a *single input* variable.
-/

namespace SIT.FragBuss
open Semantics FragLength

def rise : Formula :=
  .imp (.le (.var 0) (.var 3))
    (.bex 4 (.var 1) (.bex 5 (.var 1) (.bex 6 (.var 1)
      (.pair (.eq (.succ (.var 5)) (.var 4))
        (.pair (.eq (.len (.var 5)) (.mul (.var 0) (.var 2)))
          (.pair (.eq (.len (.var 4)) (.succ (.mul (.var 0) (.var 2))))
            (.eq (.mul (.var 7) (.var 6)) (.var 5))))))))

theorem rise_test : rise.test 1 = true := by decide

def four : Term := .succ (.succ (.succ .one))

/-- Input is variable 0. -/
def wordDomain : Formula :=
  .bex 1 (.len (.var 0)) (.eq (.len (.var 0)) (.succ (.mul (.var 1) four)))

theorem wordDomain_sharp : wordDomain.test 0 = true := by decide

namespace Ops.Models
variable {D : Type} {R : Ops D} {i : Nat} (h : R.Models i)

theorem eval_four (σ : Val D) : R.eval σ four = h.ring.emb 4 := by
  have e (n : Nat) : R.succ (h.ring.emb n) = h.ring.emb (n+1) := (h.ring.succ _ _).mpr rfl
  simp only [four,Ops.eval,← h.emb_one,e]

variable (hi : 1 ≤ i)
include hi

theorem rise_ind (p j : D) : Ind h.ring (h.lenOps.Rise p j) := by
  let σ : Val D := fun k => if k = 1 then p else if k = 2 then h.ring.emb 4 else
    if k = 3 then j else h.ring.emb 15
  refine h.ind_iff rise (Formula.mono hi rise_test) σ ?_
  intro a
  simp [rise,sat_pair,Ops.sat,Ops.eval, Functional.Ops.succ,
    Semantics.set,σ,Len.Rise,Functional.Ops.graphs]

theorem radix_iff (p : D) :
    h.ring.Radix p ↔ ∃ j, h.lenOps.Jump (R.mul j (h.ring.emb 4)) p := by
  simp only [← h.mul_eq]
  exact ⟨Len.radix_index (h.ind.weak hi) h.open_length (h.descent_ind hi) (h.rise_ind hi),
    fun ⟨_,a⟩ => a.radix (h.ind.weak hi) h.open_length (h.descent_ind hi) (h.rise_ind hi _ _)⟩

theorem code_iff (x : D) :
    (∃ w : h.ring.Word, w.code = x) ↔
    ∃ j, R.le j (R.len x) ∧ R.len x = R.succ (R.mul j (h.ring.emb 4)) := by
  simpa [Functional.Ops.succ] using
    Len.code_iff (h.ind.weak hi) h.open_length (h.descent_ind hi) (h.rise_ind hi) x

theorem wordDomain_sat (σ : Val D) :
    R.sat σ wordDomain ↔ ∃ w : h.ring.Word, w.code = σ 0 := by
  rw [h.code_iff hi]
  simp [wordDomain,Ops.sat,h.eval_four,Ops.eval,Semantics.set]

theorem code_length (w : h.ring.Word) :
    ∃ j, R.le j (R.len w.code) ∧ R.len w.code = R.succ (R.mul j (h.ring.emb 4)) :=
  (h.code_iff hi _).mp ⟨w,rfl⟩

end Ops.Models
end SIT.FragBuss
