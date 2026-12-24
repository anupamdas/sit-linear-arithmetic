import Blocks.Absolute

/-!
# Substituting parameters in sharp induction formulas

The local definability interface tracks genuine syntax. These lemmas
allow an arbitrary standard valuation as parameters, then bind an index
and substitute a term, preserving the sharp bounds.
-/
namespace Blocks.Local
open SIT SIT.Semantics SIT.FragBuss SIT.Sharp SIT.FragDef

def slots : Term → Nat
  | .var i => i+1
  | .zero | .one => 0
  | .succ t | .len t | .half t => slots t
  | .add t s | .mul t s | .msp t s => max (slots t) (slots s)

def arity : Formula → Nat
  | .eq t s | .le t s => max (slots t) (slots s)
  | .imp a b | .iff a b => max (arity a) (arity b)
  | .neg a | .all _ a | .ex _ a => arity a
  | .ball _ t a | .bex _ t a => max (slots t) (arity a)

variable {D : Type} {R : Ops D} {Γ Δ : Ctx D} {τ : Γ.X → Val D} {r : Δ.X → Γ.X}
  {n : Nat} {a : Formula} {s : Term}

def Env (R : Ops D) (Γ : Ctx D) (n : Nat) (τ : Γ.X → Val D) :=
  ∀ i, i < n → Num R Γ (fun x => τ x i)

/-- A fixed standard list of free parameters can be bound in advance. -/
def frame (n : Nat) (σ : Val D) : Ctx D where
  X := Unit
  next := n
  sat ρ _ := ∀ i, i < n → ρ i = σ i
  stable := by
    intro ρ _ h i hi v j hj
    rw [set_other (by omega : j ≠ i)]
    exact h _ hj

theorem in_frame (n : Nat) (σ : Val D) : (frame n σ).sat σ () :=
  fun _ _ => rfl

theorem frame_env (R : Ops D) (n : Nat) (σ : Val D) :
    Env R (frame n σ) n (fun _ => σ) := by
  intro i hi
  exact ⟨.var i,fun j hj => by
    change n ≤ j at hj
    simp [Term.omits,show j ≠ i by omega],fun _ _ h => h i hi⟩

theorem Env.lift (h : Env R Γ n τ) (e : Ext Δ Γ r) :
    Env R Δ n (fun x => τ (r x)) :=
  fun i hi => (h i hi).lift e

theorem Env.set (h : Env R Γ n τ) (i : Nat) {v : Fn Γ} (hv : Num R Γ v) :
    Env R Γ n (fun x => Semantics.set (τ x) i (v x)) := by
  intro j hj
  by_cases e : j = i
  · subst j; simp only [set_self]; exact hv
  · simp only [set_other e]; exact h j hj

theorem Env.value (h : Env R Γ n τ) (hs : slots s ≤ n) :
    Num R Γ (fun x => R.eval (τ x) s) := by
  induction s with
  | var i => exact h i hs
  | zero => exact Num.zero _ _
  | one => exact Num.one _ _
  | succ t ih => exact (ih hs).succ
  | half t ih => exact (ih hs).half
  | len t ih => exact (ih hs).len
  | add t u ht hu => exact (ht (Nat.max_le.mp hs).1).add (hu (Nat.max_le.mp hs).2)
  | mul t u ht hu => exact (ht (Nat.max_le.mp hs).1).mul (hu (Nat.max_le.mp hs).2)
  | msp t u ht hu => exact (ht (Nat.max_le.mp hs).1).msp (hu (Nat.max_le.mp hs).2)

theorem Env.test (h : Env R Γ n τ) (ha : arity a ≤ n) (ok : OnlyLengths a) :
    Pred R Γ (fun x => R.sat (τ x) a) := by
  induction a generalizing Γ with
  | eq t s => exact (h.value (Nat.max_le.mp ha).1).eqS (h.value (Nat.max_le.mp ha).2)
  | le t s => exact (h.value (Nat.max_le.mp ha).1).leS (h.value (Nat.max_le.mp ha).2)
  | all | ex => contradiction
  | neg a ih => exact (ih h ha ok).neg
  | imp a b ia ib =>
    exact (ia h (Nat.max_le.mp ha).1 ok.1).imp (ib h (Nat.max_le.mp ha).2 ok.2)
  | iff a b ia ib =>
    exact (ia h (Nat.max_le.mp ha).1 ok.1).iff (ib h (Nat.max_le.mp ha).2 ok.2)
  | ball i t a ih =>
    obtain ⟨omitT,ht,ok⟩ := ok
    simp only [Ops.sat,R.eval_set _ i _ t omitT]
    cases t with
    | len t =>
      apply (h.value (s := t) (Nat.max_le.mp ha).1).sharpAll
        (F := fun x z => R.sat (Semantics.set (τ x) i z) a)
      intro Δ r e v hv
      exact ih ((h.lift e).set i hv) (Nat.max_le.mp ha).2 ok
    | _ => contradiction
  | bex i t a ih =>
    obtain ⟨omitT,ht,ok⟩ := ok
    simp only [Ops.sat,R.eval_set _ i _ t omitT]
    cases t with
    | len t =>
      apply (h.value (s := t) (Nat.max_le.mp ha).1).sharpEx
        (F := fun x z => R.sat (Semantics.set (τ x) i z) a)
      intro Δ r e v hv
      exact ih ((h.lift e).set i hv) (Nat.max_le.mp ha).2 ok
    | _ => contradiction

end Blocks.Local

