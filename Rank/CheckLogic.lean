import Rank.CheckTests

/-!
# Combinations of arithmetic tests with one-sided witnesses
-/

namespace Rank.Gap.Check

open SIT SIT.FragBuss SIT.FragDef SIT.Semantics SIT.Words Blocks.Parser Blocks.Plain Rank.Engine Rank.Warp
open scoped SIT.Sharp
open SIT.Sharp.Recast
noncomputable section
variable   {m : Engine} {s : m.X} {d : Outside} {k j : ℕ} {Γ Δ Ξ : Frame} {e : Γ.Layout} {f g : Expression Γ} {P Q : Condition Γ}


theorem Positive.and (a : Positive Γ P) (b : Positive Γ Q) :
    Positive Γ (fun m x => P m x ∧ Q m x) :=
  ⟨fun e => (a.defines e).conj (b.defines e),fun d x => and_congr (a.absolute d x) (b.absolute d x),
    fun h e p => (a.accept h e p.1).join h (b.accept h e p.2)⟩

theorem Positive.or (a : Positive Γ P) (b : Positive Γ Q) :
    Positive Γ (fun m x => P m x ∨ Q m x) where
  defines e := (a.defines e).disj (b.defines e)
  absolute d x := or_congr (a.absolute d x) (b.absolute d x)
  accept h e p := Or.elim p (fun g => (a.accept h e g).map fun _ _ => Or.inl)
    (fun g => (b.accept h e g).map fun _ _ => Or.inr)

theorem Positive.when (a : Signed Γ P) (b : Positive Γ Q) :
    Positive Γ (fun m x => P m x → Q m x) where
  defines e := (a.defines e).impl (b.defines e)
  absolute d x := imp_congr (a.absolute d x) (b.absolute d x)
  accept := by
    intro m _ s x h e p
    by_cases u : P m x
    · exact (b.accept h e (p u)).map fun _ _ t _ => t
    exact (a.neg.pro.accept h e u).map fun _ _ z t => (z t).elim

theorem Signed.congr (a : Signed Γ P) (r : ∀ m x, P m x ↔ Q m x) :
    Signed Γ Q := (funext fun m => funext fun x => propext (r m x) : P=Q) ▸ a

theorem Positive.congr (a : Positive Γ P) (r : ∀ m x, P m x ↔ Q m x) :
    Positive Γ Q := (funext fun m => funext fun x => propext (r m x) : P=Q) ▸ a

theorem Signed.const (Γ : Frame) (p : Prop) : Signed Γ (fun _ _ => p) := by
  have a := (zeroValue (Γ := Γ)).eq zeroValue
  by_cases e : p
  · exact a.congr (fun _ _ => iff_of_true rfl e)
  exact a.neg.congr (fun _ _ => iff_of_false (fun z => z rfl) e)

theorem Positive.every {I : Type} {R : I → Condition Γ} (l : List I)
    (p : ∀ i ∈ l, Positive Γ (R i)) :
    Positive Γ (fun m x => ∀ i ∈ l, R i m x) := by
  induction l with
  | nil => simpa only [List.not_mem_nil,false_implies,implies_true] using (Signed.const Γ True).pro
  | cons i l ih =>
    simp only [List.forall_mem_cons] at p ⊢
    exact p.1.and (ih p.2)

theorem Signed.every {I : Type} {R : I → Condition Γ} (l : List I)
    (p : ∀ i ∈ l, Signed Γ (R i)) :
    Signed Γ (fun m x => ∀ i ∈ l, R i m x) := by
  induction l with
  | nil => simpa only [List.not_mem_nil,false_implies,implies_true] using Signed.const Γ True
  | cons i l ih =>
    simp only [List.forall_mem_cons] at p ⊢
    exact p.1.and (ih p.2)


end
end Rank.Gap.Check

