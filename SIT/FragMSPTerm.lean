import SIT.FragMSPValue

/-! # Passing the values of nested terms to old-language induction matrices -/
namespace SIT.FragBuss.Elim
open Semantics
variable {i k : Nat} {ρ : Nat → Nat}

theorem term (hi : 1 ≤ i) (t : Term) (b : Scope k ρ) :
    Value i k (fun m σ => m.R.eval (σ ∘ ρ) t) := by
  induction t generalizing k with
  | var x => exact plain hi (.var (ρ x)) rfl (by simp [Term.omits,Ne.symm (Nat.ne_of_lt (b x))])
  | zero => exact plain hi .zero rfl rfl
  | one => exact plain hi .one rfl rfl
  | succ t ih | half t ih | len t ih =>
    intro F sf body
    first
    | refine ih b (F := fun m σ d => F m σ (m.R.succ d)) (fun j e m σ d v => sf j e m σ d _) ?_
    | refine ih b (F := fun m σ d => F m σ (m.R.half d)) (fun j e m σ d v => sf j e m σ d _) ?_
    | refine ih b (F := fun m σ d => F m σ (m.R.len d)) (fun j e m σ d v => sf j e m σ d _) ?_
    all_goals
      intro u eu
      have s : Stable (u+1) F := fun j e => sf j (by omega)
      have a := fun j (e : u+1 ≤ j) => body j (by omega)
      have o : (Term.var u).omits (u+1) = true := by simp [Term.omits]
      first
      | exact plain hi (.succ (.var u)) rfl o s a
      | exact plain hi (.half (.var u)) rfl o s a
      | exact plain hi (.len (.var u)) rfl o s a
  | add t u ih jh | mul t u ih jh | msp t u ih jh =>
    intro F sf body
    first
    | refine ih b (F := fun m σ d => F m σ (m.R.add d (m.R.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih b (F := fun m σ d => F m σ (m.R.mul d (m.R.eval (σ ∘ ρ) u))) ?_ ?_
    | refine ih b (F := fun m σ d => F m σ (m.R.msp d (m.R.eval (σ ∘ ρ) u))) ?_ ?_
    · intro j e m σ d v
      simp only [b.set_eq e]
      exact sf j e m σ d _
    · intro l el
      first
      | refine jh (b.mono (Nat.le.step el)) (F := fun m σ d => F m σ (m.R.add (σ l) d)) ?_ ?_
      | refine jh (b.mono (Nat.le.step el)) (F := fun m σ d => F m σ (m.R.mul (σ l) d)) ?_ ?_
      | refine jh (b.mono (Nat.le.step el)) (F := fun m σ d => F m σ (m.R.msp (σ l) d)) ?_ ?_
      · intro j e m σ d v
        simp only [set_other (show l ≠ j by omega)]
        exact sf j (by omega) m σ d _
      · intro j ej
        have s : Stable (j+1) F := fun z e => sf z (by omega)
        have a := fun z (e : j+1 ≤ z) => body z (by omega)
        first
        | exact plain hi (.add (.var l) (.var j)) rfl
            (by simp [Term.omits,show j+1 ≠ l by omega]) s a
        | exact plain hi (.mul (.var l) (.var j)) rfl
            (by simp [Term.omits,show j+1 ≠ l by omega]) s a
        | exact shift hi (x := l) (y := j) (by omega) (by omega) s a

def Compiles (i : Nat) (P : Pred) :=
  ∀ ⦃k : Nat⦄ ⦃ρ : Nat → Nat⦄, Scope k ρ → Rep i (fun m σ => P m (σ ∘ ρ))

theorem comparison (hi : 1 ≤ i) (t u : Term) (rel : ∀ m : Base, m.D → m.D → Prop)
    (rep : ∀ x y, Rep i (fun m σ => rel m (σ x) (σ y))) :
    Compiles i (fun m σ => rel m (m.R.eval σ t) (m.R.eval σ u)) := by
  intro k ρ b
  apply term hi t b (F := fun m σ d => rel m d (m.R.eval (σ ∘ ρ) u))
  · intro j e m σ d v
    simp only [b.set_eq e]
  intro l el
  apply term hi u (b.mono (Nat.le.step el)) (F := fun m σ d => rel m (σ l) d)
  · intro j e m σ d v
    simp only [set_other (show l ≠ j by omega)]
  exact fun j _ => rep l j

end SIT.FragBuss.Elim
