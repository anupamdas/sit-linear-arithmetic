import SIT.SetParam
import SIT.Num
import SIT.Pred

/-! Complete recursion for numeralwise representability. A finite table
    is checked against the recurrence at every index through the input.
    Arbitrary model tables induce ordinary predicates on standard indices. -/
namespace SIT.Rep
variable {Γ : Ctx} {n u : Γ.X → Nat}

theorem Pred.recognizeParam (hn : Num Γ n) (hu : Num Γ u)
    (P : Nat → Nat → Prop) (step : (Nat → Prop) → Nat → Nat → Prop)
    (unroll : ∀ a i, P a i ↔ step (P a) a i)
    (loc : ∀ a {i} {R S : Nat → Prop}, (∀ j < i, R j ↔ S j) →
      (step R a i ↔ step S a i))
    (body : ∀ {Δ : Ctx} {F : Δ.X → Nat → Prop}, Family Δ F →
      ∀ {a i : Δ.X → Nat}, Num Δ a → Num Δ i →
        Pred Δ (fun x => step (F x) (a x) (i x))) :
    Pred Γ (fun x => P (u x) (n x)) := by
  let pass (x : Γ.X) (F : Nat → Prop) :=
    F (n x) ∧ ∀ i ≤ n x, (F i ↔ step F (u x) i)
  have eqv : ∀ x, (∃ F, pass x F) ↔ P (u x) (n x) := by
    intro x
    constructor
    · rintro ⟨F, ht, h⟩
      have same : ∀ j ≤ n x, F j ↔ P (u x) j := by
        intro j
        induction j using Nat.strongRecOn with
        | ind i ih =>
          intro hi
          exact (h _ hi).trans ((loc _ (fun k hk => ih k hk (by omega))).trans
            (unroll _ _).symm)
      exact (same _ (Nat.le_refl _)).mp ht
    · exact fun ht => ⟨P (u x), ht, fun i _ => unroll _ i⟩
  refine Pred.congr (Pred.setEx (N := n) (p := pass) ?_ ?_) eqv
  · intro x R S agree
    apply and_congr (agree _ (Nat.le_refl _))
    refine forall_congr' (fun i => forall_congr' (fun hi => ?_))
    exact iff_congr (agree i hi) (loc _ (fun j hj => agree j (by omega)))
  · intro Δ r ext F hf
    refine Pred.and (hf (r := id) ⟨fun _ a => a,fun h => h⟩ (hn.lift ext)) ?_
    refine Pred.ball (hn.lift ext) (p := fun x i => F x i ↔ step (F x) (u (r x)) i) ?_
    intro Θ g k i hi
    exact (hf k hi).iff (body (hf.lift k) (hu.lift (ext.comp k)) hi)

theorem Pred.recognize (hn : Num Γ n)
    (P : Nat → Prop) (step : (Nat → Prop) → Nat → Prop)
    (unroll : ∀ i, P i ↔ step P i)
    (loc : ∀ {i} {R S : Nat → Prop}, (∀ j < i, R j ↔ S j) →
      (step R i ↔ step S i))
    (body : ∀ {Δ : Ctx} {F : Δ.X → Nat → Prop}, Family Δ F →
      ∀ {a : Δ.X → Nat}, Num Δ a → Pred Δ (fun x => step (F x) (a x))) :
    Pred Γ (fun x => P (n x)) := by
  apply Pred.recognizeParam hn hn (fun _ => P) (fun f _ => step f)
    (fun _ => unroll) (by intro _ i R S; exact loc)
  intro Δ F hf a i _ hi
  exact body hf hi

end SIT.Rep
