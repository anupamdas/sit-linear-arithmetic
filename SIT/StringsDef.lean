import SIT.Num
import SIT.Pred
import SIT.StringArithmetic

/-!
# Definability of the packed word operations

The tests are expressed using arithmetic and bounded quantification. The
representations work also at zero, where the numerical operations are total
even though zero does not encode a word.
-/

namespace SIT.Rep
open StringArithmetic

variable {Γ : Ctx} {a b : Γ.X → Nat}

theorem Num.pow2 (ha : Num Γ a) : Pred Γ (fun x => Pow2 (a x)) := by
  unfold Pow2
  refine Pred.and ((Num.const Γ 0).lt ha) ?_
  refine Pred.ball ha (p := fun x d =>
    (∃ q ≤ a x, a x = d * q) → d = 1 ∨ ∃ t ≤ a x, d = 2 * t) ?_
  intro Δ r e d hd
  have ha' := ha.lift e
  apply Pred.imp
  · refine Pred.bex ha' (p := fun x q => a (r x) = d x * q) ?_
    intro Θ s f q hq
    exact (ha'.lift f).eq ((hd.lift f).mul hq)
  · refine Pred.or (hd.eq (Num.const Δ 1)) ?_
    refine Pred.bex ha' (p := fun x t => d x = 2 * t) ?_
    intro Θ s f t ht
    exact (hd.lift f).eq ((Num.const Θ 2).mul ht)

theorem Num.pow16 (ha : Num Γ a) : Pred Γ (fun x => Pow16 (a x)) := by
  unfold Pow16
  refine Pred.and ha.pow2 ?_
  refine Pred.bex ha (p := fun x k => a x = 1 + 15 * k) ?_
  intro Δ r e k hk
  exact (ha.lift e).eq ((Num.const Δ 1).add ((Num.const Δ 15).mul hk))

theorem Num.isVar (ha : Num Γ a) : Pred Γ (fun x => IsVar (a x)) := by
  unfold IsVar
  refine Pred.bex ha (p := fun x s => Pow16 s ∧ a x = 17 * s) ?_
  intro Δ r e s hs
  exact Pred.and hs.pow16 ((ha.lift e).eq ((Num.const Δ 17).mul hs))

private theorem shiftUpper (x : Nat) : Combine.shift x ≤ x + 1 := by
  by_cases hx : x = 0
  · simp [hx, Combine.shift, Nat.log2_zero]
  exact Nat.le_trans (Combine.shift_le (Nat.pos_of_ne_zero hx)) (Nat.le_succ _)

private theorem shiftGraph (x s : Nat) :
    ((x = 0 ∧ s = 1) ∨ (Pow2 s ∧ s ≤ x ∧ x < s + s)) ↔ s = Combine.shift x := by
  by_cases hx : x = 0
  · subst x
    rw [show Combine.shift 0 = 1 by simp [Combine.shift, Nat.log2_zero]]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨_, _, _⟩)
      · rfl
      · omega
    · intro he
      exact Or.inl ⟨rfl, he⟩
  · simp only [hx, false_and, false_or]
    exact (shift_iff (Nat.pos_of_ne_zero hx)).symm

theorem Num.shift (ha : Num Γ a) : Num Γ (fun x => Combine.shift (a x)) := by
  refine Num.graph (ha.add (Num.const Γ 1)) (fun _ => shiftUpper _) ?_
  intro Δ r e s hs
  have h := ha.lift e
  refine Pred.congr ?_ (fun x => shiftGraph (a (r x)) (s x))
  exact Pred.or (Pred.and (h.eq (Num.const Δ 0)) (hs.eq (Num.const Δ 1)))
    (Pred.and hs.pow2 (Pred.and (hs.le h) (h.lt (hs.add hs))))

private theorem concatUpper (x y : Nat) :
    Combine.concat x y ≤ x + (x + 1) * y :=
  Nat.add_le_add_left (Nat.mul_le_mul (shiftUpper x) (Nat.sub_le y 1)) _

private theorem concatGraph (x y z : Nat) :
    ((y = 0 ∧ z = x) ∨ (0 < y ∧ z + Combine.shift x = x + Combine.shift x * y)) ↔
      z = Combine.concat x y := by
  cases y with
  | zero => simp [Combine.concat]
  | succ y =>
    simp only [Combine.concat, Nat.succ_sub_one, Nat.succ_ne_zero, false_and, false_or,
      Nat.succ_pos, true_and, Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_cancel_iff]

theorem Num.concat (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun x => Combine.concat (a x) (b x)) := by
  refine Num.graph (ha.add ((ha.add (Num.const Γ 1)).mul hb)) (fun _ => concatUpper _ _) ?_
  intro Δ r e z hz
  have h := ha.lift e
  have g := hb.lift e
  have s := h.shift
  refine Pred.congr ?_ (fun x => concatGraph (a (r x)) (b (r x)) (z x))
  exact Pred.or (Pred.and (g.eq (Num.const Δ 0)) (hz.eq h))
    (Pred.and ((Num.const Δ 0).lt g) ((hz.add s).eq (h.add (s.mul g))))

/-- A bounded quotient and remainder witness recover one digit. -/
theorem Num.slot {h t p d : Γ.X → Nat} (hh : Num Γ h) (ht : Num Γ t)
    (hp : Num Γ p) (hd : Num Γ d) :
    Pred Γ (fun x => Header.Slot (h x) (t x) (p x) (d x)) := by
  unfold Header.Slot
  refine Pred.and (hd.lt hh) ?_
  refine Pred.bex ht (p := fun x q =>
    ∃ r ≤ t x, r < p x ∧ t x = (h x * q + d x) * p x + r) ?_
  intro Δ f e q hq
  refine Pred.bex (ht.lift e) (p := fun x r =>
    r < p (f x) ∧ t (f x) = (h (f x) * q x + d (f x)) * p (f x) + r) ?_
  intro Θ g e' r hr
  have ext := e.comp e'
  have z := ((hh.lift ext).mul (hq.lift e')).add (hd.lift ext)
  exact Pred.and (hr.lt (hp.lift ext)) ((ht.lift ext).eq ((z.mul (hp.lift ext)).add hr))

theorem Num.isWord (ha : Num Γ a) : Pred Γ (fun x => IsWord (a x)) := by
  unfold IsWord
  refine Pred.bex ha (p := fun x s => Pow16 s ∧ a x < s + s ∧
    ∀ p ≤ s, Pow16 p → p < s → ∃ d ≤ a x, d ≤ 13 ∧ Header.Slot 16 (a x) p d) ?_
  intro Δ f e s hs
  have h := ha.lift e
  refine Pred.and hs.pow16 (Pred.and (h.lt (hs.add hs)) ?_)
  refine Pred.ball hs (p := fun x p => Pow16 p → p < s x →
    ∃ d ≤ a (f x), d ≤ 13 ∧ Header.Slot 16 (a (f x)) p d) ?_
  intro Θ g e' p hp
  refine Pred.imp hp.pow16 (Pred.imp (hp.lt (hs.lift e')) ?_)
  have h' := h.lift e'
  refine Pred.bex h' (p := fun x d => d ≤ 13 ∧ Header.Slot 16 (a (f (g x))) (p x) d) ?_
  intro Ω i e'' d hd
  exact Pred.and (hd.le (Num.const Ω 13))
    ((Num.const Ω 16).slot (h'.lift e'') (hp.lift e'') hd)

theorem Num.impCode (ha : Num Γ a) (hb : Num Γ b) :
    Num Γ (fun x => Combine.impCode (a x) (b x)) :=
  (Num.const Γ 8).add ((Num.const Γ 16).mul (ha.concat hb))

theorem Num.proofEnd (ha : Num Γ a) :
    Num Γ (fun x => Combine.proofEnd (a x)) :=
  ha.concat (Num.const Γ 29)

theorem Num.mpCode {c : Γ.X → Nat} (ha : Num Γ a) (hb : Num Γ b) (hc : Num Γ c) :
    Num Γ (fun x => Combine.mp (a x) (b x) (c x)) :=
  (ha.concat hb).concat hc.proofEnd

end SIT.Rep
