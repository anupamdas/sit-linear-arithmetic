import SIT.FragU
import SIT.FragCompile

/-!
# Compiling terms with no induction rank increase

The continuation is a predicate of the old assignment and one
new value. Each intermediate result goes in a fresh variable. The
induction is on the standard syntax of the input term.
-/
namespace SIT.FragU.Compiler
open FragTable FragPresentation FragBuss FragRank Semantics Form
variable {L : Fm} {k : Nat} {r : Ranks}
  {ρ : Nat → Nat} {P Q : ∀ m : Model, Val m.D → Prop}

def Real (L : Fm) (r : Ranks) (P : ∀ m : Model, Val m.D → Prop) :=
  ∃ a : Fm, rank L a = some r ∧ a.WF ∧ 1 ∉ a.vars ∧ ∀ m : Model, ∀ σ, m.M.sat σ a ↔ P m σ

theorem Real.congr (h : Real L r P) (e : ∀ m σ, P m σ ↔ Q m σ) : Real L r Q :=
  (funext fun m => funext fun σ => propext (e m σ) : P = Q) ▸ h

def Stable (k : Nat) (F : ∀ m : Model, Val m.D → m.D → Prop) :=
  ∀ j, k ≤ j → ∀ m σ d v, F m (set σ j d) v ↔ F m σ v

def Value (L : Fm) (k : Nat) (v : ∀ m : Model, Val m.D → m.D) :=
  ∀ ⦃r : Ranks⦄ ⦃F : ∀ m : Model, Val m.D → m.D → Prop⦄, Stable k F →
    (∀ j, k ≤ j → Real L r (fun m σ => F m σ (σ j))) →
    Real L r (fun m σ => F m σ (v m σ))

variable (cl : Clean L) (hl : ∀ m : Model, Means m.O L)
include cl hl

theorem instruction {o : Instr} (hv : o.Valid k) (hm : o.many = false) :
    Value L k (fun m σ => m.O.eval σ (o.expr .var)) := by
  intro r F sf body
  obtain ⟨a,ha,wa,na,ea⟩ := body k (Nat.le_refl _)
  have ne : k ≠ 1 := by have := hv.1; unfold active at this; omega
  refine ⟨bind L k o a,(rank_bind hv _ _).trans ha,⟨Instr.wf cl.wf k o,wa⟩,?_,?_⟩
  · simp [FragPresentation.bind,vars,ne.symm,na,Instr.avoids cl.avoids hv]
  · intro m σ
    change m.O.graphs.sat σ (bind _ _ _ _) ↔ _
    simp only [sat_bind m.h.toBasic (hl m) hv,hm,Bool.false_eq_true,ite_false,ea,set_self,sf k (Nat.le_refl _)]

theorem term (t : Term) (b : Below k ρ) :
    Value L k (fun m σ => m.O.eval (σ ∘ ρ) t) := by
  induction t generalizing k with
  | var i =>
    exact instruction cl hl (o := .copy (ρ i))
      ⟨Or.inr b.1, by simp [Instr.inputs,(b.2 i).1,Nat.ne_of_lt (b.2 i).2]⟩ rfl
  | zero =>
    exact instruction cl hl (o := .zero) ⟨Or.inr b.1,by simp [Instr.inputs]⟩ rfl
  | one =>
    intro r F sf body
    have h := instruction cl hl (o := .zero) (k := k)
      ⟨Or.inr b.1,by simp [Instr.inputs]⟩ rfl
    have g := h (r := r) (F := fun m σ d => F m σ (m.O.succ d))
      (fun j e m σ d v => sf j e m σ d (m.O.succ v))
    refine Real.congr (g ?_) ?_
    · intro i ei
      have u := instruction cl hl (o := .succ i) (k := i+1)
        ⟨Or.inr (by have := b.1; omega),by
          simp [Instr.inputs,show active i from Or.inr (Nat.le_trans b.1 ei)]⟩ rfl
      exact u (F := F) (fun j e => sf j (by omega)) (fun j e => body j (by omega))
    · intro m σ; simp [Instr.expr,Ops.eval,m.h.discrete.succ_zero]
  | succ t ih | half t ih | len t ih =>
    intro r F sf body
    first
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.succ d))
        (fun j e m σ d v => sf j e m σ d _) ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.half d))
        (fun j e m σ d v => sf j e m σ d _) ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.len d))
        (fun j e m σ d v => sf j e m σ d _) ?_
    all_goals
      intro i ei
      have hi : active i := Or.inr (Nat.le_trans b.1 ei)
      have next : active (i+1) := Or.inr (by have := b.1; omega)
      have s : Stable (i+1) F := fun j e => sf j (by omega)
      have a := fun j (e : i+1 ≤ j) => body j (by omega)
      first
      | exact instruction cl hl (o := .succ i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl s a
      | exact instruction cl hl (o := .half i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl s a
      | exact instruction cl hl (o := .len i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl s a
  | add t u ih jh | mul t u ih jh | msp t u ih jh =>
    intro r F sf body
    first
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.add d (m.O.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.mul d (m.O.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih b (r := r) (F := fun m σ d => F m σ (m.O.msp d (m.O.eval (σ ∘ ρ) u))) ?_ ?_
    · intro j e m σ d v
      simp only [b.set_eq e]
      exact sf j e m σ d _
    · intro i ei
      first
      | refine jh (b.mono (Nat.le.step ei)) (r := r)
          (F := fun m σ d => F m σ (m.O.add (σ i) d)) ?_ ?_
      | refine jh (b.mono (Nat.le.step ei)) (r := r)
          (F := fun m σ d => F m σ (m.O.mul (σ i) d)) ?_ ?_
      | refine jh (b.mono (Nat.le.step ei)) (r := r)
          (F := fun m σ d => F m σ (m.O.msp (σ i) d)) ?_ ?_
      · intro j e m σ d v
        simp only [set_other (show i ≠ j by omega)]
        exact sf j (by omega) m σ d _
      · intro j ej
        have hi : active i := Or.inr (Nat.le_trans b.1 ei)
        have hj : active j := Or.inr (by have := b.1; omega)
        have next : active (j+1) := Or.inr (by have := b.1; omega)
        have s : Stable (j+1) F := fun k e => sf k (by omega)
        have a := fun k (e : j+1 ≤ k) => body k (by omega)
        first
        | exact instruction cl hl (o := .add i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl s a
        | exact instruction cl hl (o := .mul i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl s a
        | exact instruction cl hl (o := .msp i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl s a

end SIT.FragU.Compiler
