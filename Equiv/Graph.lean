import Equiv.Controls
import SIT.FragCompileTerm

/-! A purely bounded graph compiler. Index 2 holds the majorant, 3 holds one.
Output slots and the temporary registers for nested terms are disjoint
from the actual inputs. -/
namespace SIT.Presentation
open Functional Semantics Form FragPresentation
variable {D : Type} {R : Ops D} {σ : Val D} {k z : Nat} {ρ : Nat → Nat}

def existsBelow (k : Nat) (a : Fm) : Fm := neg (bd k 2 (neg a))

theorem below_sat (R : Ops D) (σ : Val D) (a : Fm) (e : 5 ≤ k) :
    R.graphs.sat σ (existsBelow k a) ↔
      ∃ u, R.le u (σ 2) ∧ R.graphs.sat (set σ k u) a := by
  simp [existsBelow,Str.sat,set_other (show 2 ≠ k by omega), Ops.graphs]

def Good (a : Fm) := a.bounded = true ∧ 1 ∉ a.vars

theorem Good.bex {a : Fm} (e : 5 ≤ k) (g : Good a) : Good (existsBelow k a) := by
  simp [Good,existsBelow,vars,bounded,g.1,g.2]
  omega

theorem Good.meet {a b : Fm} (f : Good a) (g : Good b) : Good (conj a b) := by
  simp [Good,conj,vars,bounded,f.1,f.2,g.1,g.2]

def graph (ρ : Nat → Nat) (k z : Nat) : Term → Fm
  | .var x => .atom (.eq (ρ x) z)
  | .zero => .atom (.zero z)
  | .one => .atom (.eq 3 z)
  | .succ t => existsBelow k (conj (graph ρ (k+1) k t) (.atom (.succ k z)))
  | .add s t => existsBelow k (conj (graph ρ (k+1) k s)
      (existsBelow (k+1) (conj (graph ρ (k+2) (k+1) t) (.atom (.add k (k+1) z)))))
  | .mul s t => existsBelow k (conj (graph ρ (k+1) k s)
      (existsBelow (k+1) (conj (graph ρ (k+2) (k+1) t) (.atom (.mul k (k+1) z)))))

theorem graph_good (h : Below k ρ) (hz : 5 ≤ z) (t : Term) : Good (graph ρ k z t) := by
  have e := h.1
  induction t generalizing k z with
  | var x =>
    have f := (h.2 x).1
    unfold active at f
    simp [graph,Good,vars,Atom.vars,bounded]
    omega
  | one | zero => simp [graph,Good,vars,Atom.vars,bounded]; omega
  | succ t ih =>
    apply Good.bex e
    refine (ih (h.mono (Nat.le_succ _)) e (by omega)).meet ?_
    simp [Good,vars,Atom.vars,bounded]; omega
  | add s t ih jh | mul s t ih jh =>
    apply Good.bex e
    refine (ih (h.mono (Nat.le_succ _)) e (by omega)).meet (Good.bex (by omega) ?_)
    refine (jh (h.mono (show k ≤ k+2 by omega)) (by omega) (by omega)).meet ?_
    simp [Good,vars,Atom.vars,bounded]; omega

private theorem read_value {v b : D} {P : D → Prop} (e : R.le v b) :
    (∃ d, R.le d b ∧ d = v ∧ P d) ↔ P v :=
  ⟨by rintro ⟨_,_,rfl,u⟩; exact u, fun a => ⟨_,e,rfl,a⟩⟩

theorem graph_sat (h : Below k ρ) (hz : z < k) (o : σ 3 = R.one) (t : Term)
    (u : Fits R (σ 2) (σ ∘ ρ) t) :
    R.graphs.sat σ (graph ρ k z t) ↔ σ z = R.eval (σ ∘ ρ) t := by
  induction t generalizing k z σ with
  | var x => exact eq_comm
  | zero => rfl
  | one => exact (show σ 3 = σ z ↔ σ z = R.one by rw [o,eq_comm])
  | succ t ih =>
    have e := h.1
    have r (v : D) := ih (h.mono (Nat.le_succ _)) (Nat.lt_succ_self k)
      (σ := set σ k v) (by rwa [set_other (by omega : 3 ≠ k)])
      (by rw [h.set_eq (Nat.le_refl k),set_other (by omega : 2 ≠ k)]; exact u.2)
    simp only [graph,below_sat R _ _ e, Str.sat_conj,r,h.set_eq (Nat.le_refl k),
      Str.sat,Str.atomic,set_self,set_other (Nat.ne_of_lt hz)]
    rw [read_value u.2.bound]
    exact eq_comm
  | add s t ih jh | mul s t ih jh =>
    have e := h.1
    have r (v : D) := ih (h.mono (Nat.le_succ _)) (Nat.lt_succ_self k)
      (σ := set σ k v) (by rwa [set_other (by omega : 3 ≠ k)])
      (by rw [h.set_eq (Nat.le_refl k),set_other (by omega : 2 ≠ k)]; exact u.2.1)
    have w (v d : D) := jh (h.mono (show k ≤ k+2 by omega)) (Nat.lt_succ_self (k+1))
      (σ := set (set σ k v) (k+1) d) (by rwa [set_other (by omega : 3 ≠ k+1),set_other (by omega : 3 ≠ k)])
      (by rw [h.set_eq (Nat.le_succ k),h.set_eq (Nat.le_refl k),
        set_other (by omega : 2 ≠ k+1),set_other (by omega : 2 ≠ k)]; exact u.2.2)
    simp only [graph,below_sat R _ _ e,below_sat R _ _ (by omega : 5 ≤ k+1), Str.sat_conj,r,w,
      h.set_eq (Nat.le_refl k),h.set_eq (Nat.le_succ k), set_other (by omega : 2 ≠ k),
      Str.sat,Str.atomic,set_self,set_other (Nat.ne_of_lt hz),set_other (by omega : k ≠ k+1),
      set_other (by omega : z ≠ k+1)]
    rw [read_value u.2.1.bound,read_value u.2.2.bound]
    exact eq_comm

end SIT.Presentation
