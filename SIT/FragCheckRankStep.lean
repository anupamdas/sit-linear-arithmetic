import SIT.FragCheckFoldLocal
import SIT.FragMatrixDef
import SIT.FragMatrixStandard

/-!
# Local transition for the two polarities of a fixed rank

The positive universal test uses the negative test one rank lower.
The negative universal test refers to the child at the current rank.
Biconditionals require both signs of both operands.
-/
namespace SIT.FragCheck.Fold
open FragDef FragTable FragScan Words
noncomputable section
variable {m : Model} (G : Parser m) (i : Nat) (lower : W m → Prop)

def univ (b : Bool) (v : Values m) (a : W m) :=
  if b then 2 ≤ i ∧ lower a else 1 ≤ i ∧ v false a m.stream.empty

def body (t u : W m) (b : Bool) (v : Values m) :=
  (t = m.R.word [.neg] → G.form u ∧ v (!b) u m.stream.empty) ∧
  (t = m.R.word [.imp] → ∃ x y, u = x ⋄ y ∧ G.form x ∧ G.form y ∧
    v (!b) x y ∧ v b y m.stream.empty) ∧
  (t = m.R.word [.iff] → ∃ x y, u = x ⋄ y ∧ G.form x ∧ G.form y ∧
    v false x y ∧ v true y m.stream.empty ∧ v false y m.stream.empty ∧ v true x y) ∧
  (t = m.R.word [.all] → ∃ x a, u = x ⋄ a ∧ x.isName ∧ G.form a ∧ univ i lower b v a) ∧
  (t = m.R.word [.bd] → ∃ x y a, u = (x ⋄ y) ⋄ a ∧ x.isName ∧ y.isName ∧
    G.form a ∧ univ i lower b v a)

def rule (a : W m) (b : Bool) (v : Values m) :=
  ∃ t u, a = t ⋄ u ∧ One t ∧ body G i lower t u b v

private theorem univ_ext {v w : Values m} {a : W m} (b : Bool)
    (e : v false a m.stream.empty ↔ w false a m.stream.empty) :
    univ i lower b v a ↔ univ i lower b w a := by
  cases b <;> simp [univ,e]

theorem rule_ext {a : W m} {v w : Values m} {b : Bool}
    (h : ∀ (c : Bool) (d r l : W m), G.form d → l ≠ m.stream.empty →
      a = l ⋄ d ⋄ r → (v c d r ↔ w c d r)) :
    rule G i lower a b v ↔ rule G i lower a b w := by
  refine exists_congr fun t => exists_congr fun u => and_congr_right fun eq =>
    and_congr_right fun ht => ?_
  have ne (z : W m) : t ⋄ z ≠ m.stream.empty := fun e => ht.ne (m.stream.unit e).1
  have one (c) (hu : G.form u) := h c u m.stream.empty t hu ht.ne (by rw [rightId,eq])
  have left (c) (x y : W m) (he : u = x ⋄ y) (hx : G.form x) :=
    h c x y t hx ht.ne (by rw [eq,he])
  have right (c) (x y : W m) (he : u = x ⋄ y) (hy : G.form y) :=
    h c y m.stream.empty (t ⋄ x) hy (ne _) (by rw [rightId,assoc,eq,he])
  unfold body
  refine and_congr (imp_congr_right fun _ => and_congr_right (one _)) ?_
  refine and_congr (imp_congr_right fun _ => exists_congr fun x => exists_congr fun y =>
    and_congr_right fun e => and_congr_right fun hx => and_congr_right fun hy =>
      and_congr (left _ x y e hx) (right _ x y e hy)) ?_
  refine and_congr (imp_congr_right fun _ => exists_congr fun x => exists_congr fun y =>
    and_congr_right fun e => and_congr_right fun hx => and_congr_right fun hy =>
      and_congr (left _ x y e hx) (and_congr (right _ x y e hy)
        (and_congr (right _ x y e hy) (left _ x y e hx)))) ?_
  refine and_congr (imp_congr_right fun _ => exists_congr fun x => exists_congr fun y =>
    and_congr_right fun e => and_congr_right fun _ => and_congr_right fun hy =>
      univ_ext i lower b (right _ x y e hy)) ?_
  exact imp_congr_right fun _ => exists_congr fun x => exists_congr fun z => exists_congr fun y =>
    and_congr_right fun e => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun hy => univ_ext i lower b (right _ (x ⋄ z) y e hy)

private theorem constant (m : Model) (Γ : Ctx m.D) (P : Prop) :
    Both m.O Γ (fun _ => P) := by
  have q := (Num.zero m.O Γ).eq (Num.zero m.O Γ)
  by_cases h : P
  · exact q.congr (fun _ => iff_of_true rfl h)
  · exact q.neg.congr (fun _ => iff_of_false (fun f => f rfl) h)

variable {G i lower} {Γ : Ctx m.D} {a : WFn m.h Γ} {v : Γ.X → Values m}
local notation "hi" => (Nat.le_refl 1)

private theorem univ_def (i : Nat) (hl : Delta m.h lower) (ha : WNum m.h Γ a)
    (hv : CanEval m Γ v) (b : Bool) :
    Both m.O Γ (fun x => univ i lower b (v x) (a x)) := by
  have e : Ext Γ Γ id := ⟨Nat.le_refl _,fun h => h⟩
  cases b
  · exact (constant m Γ (1 ≤ i)).and (hv e ha (WNum.empty m.h Γ) false)
  · exact (constant m Γ (2 ≤ i)).and (hl ha)

theorem rule_def (G : Parser m) (i : Nat) (hl : Delta m.h lower)
    (ha : WNum m.h Γ a) (hv : CanEval m Γ v) (b : Bool) :
    Both m.O Γ (fun x => rule G i lower (a x) b (v x)) := by
  apply ha.cut hi (F := fun x t u => One t ∧ body G i lower t u b (v x))
  intro Δ r e t u ht hu
  have tag (d : Tok) := ht.eq (WNum.word m.h Δ [d])
  have empty (Θ : Ctx m.D) := WNum.empty m.h Θ
  refine (ht.scale.eq (Num.emb m.h Δ 16)).and ?_
  unfold body
  refine ((tag .neg).imp ((G.test hu).and (hv e hu (empty _) (!b)))).and ?_
  refine ((tag .imp).imp ?_).and ?_
  · apply hu.cut hi
    intro Θ s f x y hx hy
    exact (G.test hx).and ((G.test hy).and
      ((hv (e.comp f) hx hy (!b)).and (hv (e.comp f) hy (empty _) b)))
  refine ((tag .iff).imp ?_).and ?_
  · apply hu.cut hi
    intro Θ s f x y hx hy
    exact (G.test hx).and ((G.test hy).and
      ((hv (e.comp f) hx hy false).and ((hv (e.comp f) hy (empty _) true).and
        ((hv (e.comp f) hy (empty _) false).and (hv (e.comp f) hx hy true)))))
  refine Both.and ((tag .all).imp ?_) ((tag .bd).imp ?_)
  · apply hu.cut hi
    intro Θ s f x y hx hy
    exact (Delta.isName m.h hx).and ((G.test hy).and
      (univ_def i hl hy (v := fun z => v (r (s z))) (fun g => hv ((e.comp f).comp g)) b))
  · apply hu.subword hi
    intro Θ s f x y a hx hy ha
    exact (Delta.isName m.h hx).and ((Delta.isName m.h hy).and ((G.test ha).and
      (univ_def i hl ha (v := fun z => v (r (s z))) (fun g => hv ((e.comp f).comp g)) b)))

def engine (G : Parser m) (i : Nat) (hl : Delta m.h lower) : Engine G where
  op := rule G i lower
  agree := rule_ext G i lower
  test := fun ha hv b => rule_def G i hl ha hv b

end
end SIT.FragCheck.Fold
