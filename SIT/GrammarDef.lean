import SIT.Grammar
import SIT.StringsDef
import SIT.RecRep

/-!
# Uniform definitions for the two prefix grammars

The numeric constructor codes are built from arithmetic and word
concatenation.  Each grammar step consults a family of previously
recognized words, with every query strictly below the current input.
-/

namespace SIT.Rep
open Grammar StringArithmetic

variable {Γ : Ctx} {a b c n : Γ.X → Nat}

theorem Num.unary (ha : Num Γ a) (d : Nat) :
    Num Γ (fun x => Grammar.unary d (a x)) :=
  (Num.const Γ d).add ((Num.const Γ 16).mul ha)

theorem Num.binary (ha : Num Γ a) (hb : Num Γ b) (d : Nat) :
    Num Γ (fun x => Grammar.binary d (a x) (b x)) :=
  (ha.concat hb).unary d

theorem Num.ternary (ha : Num Γ a) (hb : Num Γ b) (hc : Num Γ c) (d : Nat) :
    Num Γ (fun x => Grammar.ternary d (a x) (b x) (c x)) :=
  (ha.concat hb).binary hc d

/-- Strictly bounded existential quantifiers for one, two, or three
codes. The supplied body receives all witnesses in the same context. -/
theorem Pred.below (hn : Num Γ n) {p : Γ.X → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a : Δ.X → Nat}, Num Δ a → Pred Δ (fun x => p (r x) (a x))) :
    Pred Γ (fun x => ∃ i < n x, p x i) := by
  refine Pred.congr (Pred.bex hn (p := fun x i => i < n x ∧ p x i) ?_) ?_
  · intro Δ r e a ha
    exact (ha.lt (hn.lift e)).and (hp e ha)
  · intro x
    exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩, fun ⟨i,hi,h⟩ => ⟨i,Nat.le_of_lt hi,hi,h⟩⟩

theorem Pred.below2 (hn : Num Γ n) {p : Γ.X → Nat → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a b : Δ.X → Nat}, Num Δ a → Num Δ b → Pred Δ (fun x => p (r x) (a x) (b x))) :
    Pred Γ (fun x => ∃ i < n x, ∃ j < n x, p x i j) := by
  refine Pred.below hn (p := fun x i => ∃ j < n x, p x i j) ?_
  intro Δ r e a ha
  refine Pred.below (hn.lift e) (p := fun x j => p (r x) (a x) j) ?_
  intro Θ s f b hb
  exact hp (e.comp f) (ha.lift f) hb

theorem Pred.below3 (hn : Num Γ n) {p : Γ.X → Nat → Nat → Nat → Prop}
    (hp : ∀ {Δ : Ctx} {r : Δ.X → Γ.X}, Ext Δ Γ r →
      ∀ {a b c : Δ.X → Nat}, Num Δ a → Num Δ b → Num Δ c →
        Pred Δ (fun x => p (r x) (a x) (b x) (c x))) :
    Pred Γ (fun x => ∃ i < n x, ∃ j < n x, ∃ k < n x, p x i j k) := by
  refine Pred.below hn (p := fun x i => ∃ j < n x, ∃ k < n x, p x i j k) ?_
  intro Δ r e a ha
  refine Pred.below2 (hn.lift e) (p := fun x j k => p (r x) (a x) j k) ?_
  intro Θ s f b c hb hc
  exact hp (e.comp f) (ha.lift f) hb hc

private theorem tag (Γ : Ctx) (r s : Bool) : Pred Γ (fun _ => r = s) := by
  refine ((Num.const Γ r.toNat).eq (Num.const Γ s.toNat)).congr ?_
  intro x
  cases r <;> cases s <;> decide

theorem Num.varOK (ha : Num Γ a) (r : Bool) :
    Pred Γ (fun x => Grammar.varOK r (a x)) :=
  ha.isVar.and ((tag Γ r true).imp (ha.ne (Num.const Γ (vCode 1))))

theorem Num.atomStep (hn : Num Γ n) (r : Bool) :
    Pred Γ (fun x => Grammar.atomStep r (n x)) := by
  unfold Grammar.atomStep
  refine Pred.or ?_ (Pred.or ?_ ?_)
  · refine Pred.below hn (p := fun x i => Grammar.varOK r i ∧ n x = Grammar.unary 3 i) ?_
    intro Δ u e i hi
    exact (hi.varOK r).and ((hn.lift e).eq (hi.unary 3))
  · refine Pred.below2 hn (p := fun x i j => Grammar.varOK r i ∧ Grammar.varOK r j ∧
      (n x = Grammar.binary 2 i j ∨ n x = Grammar.binary 4 i j ∨ n x = Grammar.binary 7 i j)) ?_
    intro Δ u e i j hi hj
    have m := hn.lift e
    exact (hi.varOK r).and ((hj.varOK r).and ((m.eq (hi.binary hj 2)).or
      ((m.eq (hi.binary hj 4)).or (m.eq (hi.binary hj 7)))))
  · refine Pred.below3 hn (p := fun x i j k => Grammar.varOK r i ∧ Grammar.varOK r j ∧ Grammar.varOK r k ∧
      (n x = Grammar.ternary 5 i j k ∨ n x = Grammar.ternary 6 i j k)) ?_
    intro Δ u e i j k hi hj hk
    have m := hn.lift e
    exact (hi.varOK r).and ((hj.varOK r).and ((hk.varOK r).and
      ((m.eq (hi.ternary hj hk 5)).or (m.eq (hi.ternary hj hk 6)))))

theorem Num.grammarStep (hn : Num Γ n) (r : Bool)
    {F : Γ.X → Nat → Prop} (hF : Family Γ F) :
    Pred Γ (fun x => Grammar.step r (F x) (n x)) := by
  unfold Grammar.step
  refine Pred.or (hn.atomStep r) (Pred.or ?_ (Pred.or ?_ (Pred.or ?_ ?_)))
  · refine Pred.below hn (p := fun x i => F x i ∧ n x = Grammar.unary 9 i) ?_
    intro Δ u e i hi
    exact (hF e hi).and ((hn.lift e).eq (hi.unary 9))
  · refine Pred.below2 hn (p := fun x i j => F x i ∧ F x j ∧
      (n x = Grammar.binary 8 i j ∨ n x = Grammar.binary 10 i j)) ?_
    intro Δ u e i j hi hj
    have m := hn.lift e
    exact (hF e hi).and ((hF e hj).and
      ((m.eq (hi.binary hj 8)).or (m.eq (hi.binary hj 10))))
  · refine (tag Γ r false).and (Pred.below2 hn
      (p := fun x i j => IsVar i ∧ F x j ∧ n x = Grammar.binary 11 i j) ?_)
    intro Δ u e i j hi hj
    exact hi.isVar.and ((hF e hj).and ((hn.lift e).eq (hi.binary hj 11)))
  · refine Pred.below3 hn (p := fun x i j k => Grammar.varOK r i ∧ Grammar.varOK r j ∧
      (r = true → i ≠ j) ∧ F x k ∧ n x = Grammar.ternary 12 i j k) ?_
    intro Δ u e i j k hi hj hk
    exact (hi.varOK r).and ((hj.varOK r).and (((tag Δ r true).imp (hi.ne hj)).and
      ((hF e hk).and ((hn.lift e).eq (hi.ternary hj hk 12)))))

theorem Num.formCode (hn : Num Γ n) : Pred Γ (fun x => FormCode (n x)) := by
  refine Pred.recognize hn FormCode formStep form_iff form_local ?_
  intro Δ F hF i hi
  exact hi.grammarStep false hF

theorem Num.matrixCode (hn : Num Γ n) : Pred Γ (fun x => MatrixCode (n x)) := by
  refine Pred.recognize hn MatrixCode matrixStep matrix_iff matrix_local ?_
  intro Δ F hF i hi
  exact hi.grammarStep true hF

end SIT.Rep
