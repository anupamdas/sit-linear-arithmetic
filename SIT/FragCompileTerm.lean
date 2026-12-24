import SIT.FragAdmission
import SIT.FragMSPPlain

/-!
# Compiling terms with no induction rank increase

The continuation is a predicate of the old assignment and one
new value. Each intermediate result goes in a fresh variable. The
induction is on the standard syntax of the input term.
-/
namespace SIT.FragPresentation
open FragBuss FragRank Semantics Form
variable {D : Type} {R : Ops D} {L : Fm} {k : Nat} {r : Ranks}
  {ρ : Nat → Nat} {P Q : Val D → Prop}

/-- Scan actual guard positions, stopping at the guard itself. In particular,
literal subformulas in the definition of length are never treated as instructions. -/
def oldGuards : Fm → Bool
  | .atom _ => true
  | .hole i _ => nomatch i
  | .bd _ _ a | .neg a => oldGuards a
  | .imp a b | .iff a b => oldGuards a && oldGuards b
  | .all _ (.imp g a) => (Instr.guess g).plain && oldGuards a
  | .all .. => false

/-- In old mode compilation uses only the old half and semiring laws. -/
structure Supports (old : Bool) (R : Ops D) : Prop where
  discrete : R.Discrete
  half_iff (x y : D) : x = R.half y ↔ R.add x x = y ∨ R.succ (R.add x x) = y
  full : old = false → R.Basic

theorem Supports.extended (h : R.Basic) : Supports false R :=
  ⟨h.discrete,h.half_iff,fun _ => h⟩

variable {old : Bool}

theorem Supports.bind_sat (hb : Supports old R) (hl : Means R L) {x : Nat} {o : Instr}
    (h : o.Valid x) (p : old = true → o.plain = true) (a : Fm) (σ : Val D) :
    R.graphs.sat σ (bind L x o a) ↔ if o.many then
      ∀ v, R.le v (R.eval σ (o.expr .var)) → R.graphs.sat (set σ x v) a
      else R.graphs.sat (set σ x (R.eval σ (o.expr .var))) a := by
  have full (f : o.plain = false) : R.Basic := hb.full (by cases old <;> simp_all)
  simp only [bind,Str.sat,Instr.guard_sat_core hb.half_iff full hl h]
  split <;> simp_all

def Real (old : Bool) (R : Ops D) (L : Fm) (r : Ranks) (P : Val D → Prop) :=
  ∃ a : Fm, rank L a = some r ∧ a.WF ∧ 1 ∉ a.vars ∧ (old = true → oldGuards a = true) ∧ ∀ σ, R.graphs.sat σ a ↔ P σ

theorem Real.congr (h : Real old R L r P) (e : ∀ σ, P σ ↔ Q σ) : Real old R L r Q :=
  (funext fun σ => propext (e σ) : P = Q) ▸ h

def Below (k : Nat) (ρ : Nat → Nat) :=
  5 ≤ k ∧ ∀ i, active (ρ i) ∧ ρ i < k

theorem Below.mono (h : Below k ρ) {j : Nat} (e : k ≤ j) : Below j ρ :=
  ⟨Nat.le_trans h.1 e,fun i => ⟨(h.2 i).1,Nat.lt_of_lt_of_le (h.2 i).2 e⟩⟩

theorem Below.set_eq (h : Below k ρ) {j : Nat} (e : k ≤ j) (σ : Val D) (d : D) :
    (set σ j d) ∘ ρ = σ ∘ ρ := by
  funext i
  exact set_other (Nat.ne_of_lt (Nat.lt_of_lt_of_le (h.2 i).2 e)) σ d

theorem Below.extend (h : Below k ρ) (x : Nat) : Below (k+1) (set ρ x k) := by
  have := h.1
  refine ⟨by omega,fun i => ?_⟩
  by_cases hx : i = x
  · rw [hx,set_self]
    exact ⟨Or.inr h.1,Nat.lt_succ_self _⟩
  · rw [set_other hx]
    exact (h.mono (Nat.le_succ _)).2 i

theorem Below.updated (h : Below k ρ) (σ : Val D) (x : Nat) (d : D) :
    (set σ k d) ∘ (set ρ x k) = set (σ ∘ ρ) x d := by
  funext i
  by_cases e : i = x
  · simp [e]
  simp only [Function.comp_apply,set_other e,set_other (Nat.ne_of_lt (h.2 i).2)]

def Stable (k : Nat) (F : Val D → D → Prop) :=
  ∀ j, k ≤ j → ∀ σ d v, F (set σ j d) v ↔ F σ v

def Value (old : Bool) (R : Ops D) (L : Fm) (k : Nat) (v : Val D → D) :=
  ∀ ⦃r : Ranks⦄ ⦃F : Val D → D → Prop⦄, Stable k F →
    (∀ j, k ≤ j → Real old R L r (fun σ => F σ (σ j))) →
    Real old R L r (fun σ => F σ (v σ))

variable (cl : Clean L) (hb : Supports old R) (hl : Means R L)
include cl hb hl

theorem instruction {o : Instr} (hv : o.Valid k) (hm : o.many = false)
    (p : old = true → o.plain = true) :
    Value old R L k (fun σ => R.eval σ (o.expr .var)) := by
  intro r F sf body
  obtain ⟨a,ha,wa,na,pa,ea⟩ := body k (Nat.le_refl _)
  have ne : k ≠ 1 := by have := hv.1; unfold active at this; omega
  refine ⟨bind L k o a,(rank_bind hv _ _).trans ha,⟨Instr.wf cl.wf k o,wa⟩,?_,?_,?_⟩
  · simp [bind,vars,ne.symm,na,Instr.avoids cl.avoids hv]
  · intro e; simp [bind,oldGuards,Instr.guess_guard,p e,pa e]
  · intro σ
    simp only [hb.bind_sat hl hv p,hm,Bool.false_eq_true,ite_false,ea,set_self,sf k (Nat.le_refl _)]

theorem term (t : Term) (p : old = true → t.plain = true) (b : Below k ρ) :
    Value old R L k (fun σ => R.eval (σ ∘ ρ) t) := by
  induction t generalizing k with
  | var i =>
    exact instruction cl hb hl (o := .copy (ρ i))
      ⟨Or.inr b.1, by simp [Instr.inputs,(b.2 i).1,Nat.ne_of_lt (b.2 i).2]⟩ rfl (fun _ => rfl)
  | zero =>
    exact instruction cl hb hl (o := .zero) ⟨Or.inr b.1,by simp [Instr.inputs]⟩ rfl (fun _ => rfl)
  | one =>
    intro r F sf body
    have h := instruction cl hb hl (o := .zero) (k := k)
      ⟨Or.inr b.1,by simp [Instr.inputs]⟩ rfl (fun _ => rfl)
    have g := h (r := r) (F := fun σ d => F σ (R.succ d))
      (fun j e σ d v => sf j e σ d (R.succ v))
    refine Real.congr (g ?_) ?_
    · intro i ei
      have u := instruction cl hb hl (o := .succ i) (k := i+1)
        ⟨Or.inr (by have := b.1; omega),by
          simp [Instr.inputs,show active i from Or.inr (Nat.le_trans b.1 ei)]⟩ rfl (fun _ => rfl)
      exact u (F := F) (fun j e => sf j (by omega)) (fun j e => body j (by omega))
    · simp [Instr.expr,Ops.eval,hb.discrete.succ_zero]
  | succ t ih | half t ih | len t ih =>
    intro r F sf body
    first
    | refine ih p b (r := r) (F := fun σ d => F σ (R.succ d))
        (fun j e σ d v => sf j e σ d _) ?_
    | refine ih p b (r := r) (F := fun σ d => F σ (R.half d))
        (fun j e σ d v => sf j e σ d _) ?_
    | refine ih p b (r := r) (F := fun σ d => F σ (R.len d))
        (fun j e σ d v => sf j e σ d _) ?_
    all_goals
      intro i ei
      have hi : active i := Or.inr (Nat.le_trans b.1 ei)
      have next : active (i+1) := Or.inr (by have := b.1; omega)
      have s : Stable (i+1) F := fun j e => sf j (by omega)
      have a := fun j (e : i+1 ≤ j) => body j (by omega)
      first
      | exact instruction cl hb hl (o := .succ i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl (fun _ => rfl) s a
      | exact instruction cl hb hl (o := .half i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl (fun _ => rfl) s a
      | exact instruction cl hb hl (o := .len i) ⟨next,by simp [Instr.inputs,hi]⟩ rfl (fun _ => rfl) s a
  | add t u ih jh | mul t u ih jh | msp t u ih jh =>
    have ps : old = true → t.plain = true ∧ u.plain = true := by
      intro e; specialize p e; simp [Term.plain] at p <;> exact p
    intro r F sf body
    first
    | refine ih (fun e => (ps e).1) b (r := r) (F := fun σ d => F σ (R.add d (R.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih (fun e => (ps e).1) b (r := r) (F := fun σ d => F σ (R.mul d (R.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih (fun e => (ps e).1) b (r := r) (F := fun σ d => F σ (R.msp d (R.eval (σ ∘ ρ) u))) ?_ ?_
    · intro j e σ d v
      simp only [b.set_eq e]
      exact sf j e σ d _
    · intro i ei
      first
      | refine jh (fun e => (ps e).2) (b.mono (Nat.le.step ei)) (r := r)
          (F := fun σ d => F σ (R.add (σ i) d)) ?_ ?_
      | refine jh (fun e => (ps e).2) (b.mono (Nat.le.step ei)) (r := r)
          (F := fun σ d => F σ (R.mul (σ i) d)) ?_ ?_
      | refine jh (fun e => (ps e).2) (b.mono (Nat.le.step ei)) (r := r)
          (F := fun σ d => F σ (R.msp (σ i) d)) ?_ ?_
      · intro j e σ d v
        simp only [set_other (show i ≠ j by omega)]
        exact sf j (by omega) σ d _
      · intro j ej
        have hi : active i := Or.inr (Nat.le_trans b.1 ei)
        have hj : active j := Or.inr (by have := b.1; omega)
        have next : active (j+1) := Or.inr (by have := b.1; omega)
        have s : Stable (j+1) F := fun k e => sf k (by omega)
        have a := fun k (e : j+1 ≤ k) => body k (by omega)
        first
        | exact instruction cl hb hl (o := .add i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl (fun _ => rfl) s a
        | exact instruction cl hb hl (o := .mul i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl (fun _ => rfl) s a
        | exact instruction cl hb hl (o := .msp i j)
            ⟨next,by simp [Instr.inputs,hi,hj]; omega⟩ rfl (fun e => by have := p e; contradiction) s a

end SIT.FragPresentation
